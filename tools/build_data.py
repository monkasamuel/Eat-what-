"""Rebuild data.js (malls, hawker centres, coffee shops, their food) and shops.js (food elsewhere).
Usage: python tools/build_data.py [--refresh]      (--refresh first needs: pip install overturemaps)
Sources: Overture Maps places, OpenStreetMap, SFA food licences, BudgetMealGoWhere, NEA hawker centres and HDB blocks (data.gov.sg). Cached in tools/raw/.
Shops listed in closed.txt are left out."""
import hashlib, json, re, subprocess, sys, time, unicodedata, urllib.parse, urllib.request
from collections import Counter, defaultdict
from datetime import date, timedelta
from difflib import SequenceMatcher
from math import cos, hypot, radians
from pathlib import Path
from string import capwords

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "tools" / "raw"
SAVED = ROOT / "tools" / "saved"  # in git, because SFA's site turned GitHub's servers away
REFRESH = "--refresh" in sys.argv
SERVERS = ["https://overpass.kumi.systems/api/interpreter", "https://overpass-api.de/api/interpreter"]
SG = 'area["ISO3166-1"="SG"][admin_level=2]->.sg;'
BOX = "(1.22,103.6,1.475,104.05)"
GOV_API = "https://api-open.data.gov.sg/v1/public/api/datasets/{}/poll-download"
# Malls that OpenStreetMap maps as plain buildings rather than shop=mall.
EXTRA = ("PLQ Mall|Paya Lebar Quarter.*|Chinatown Point|People's Park (Complex|Centre)|HarbourFront Centre|"
         "Our Tampines Hub|Heartbeat ?@ ?Bedok|Capitol Singapore|Bukit Timah Plaza|Tanglin Place|"
         "Golden Mile Tower|Wisma Geylang Serai|Vision Exchange")
QUERIES = {
    "food": f"""[out:json][timeout:90];{SG}(nwr["shop"="mall"]["name"](area.sg);
nwr["amenity"~"^(restaurant|cafe|fast_food)$"]["name"](area.sg);nwr["amenity"="food_court"]["name"](area.sg);
nwr["shop"~"^(bakery|bubble_tea|pastry|confectionery)$"]["name"](area.sg););out geom;""",
    "extra": f'[out:json][timeout:60];(way["building"]["name"~"^({EXTRA})$"]{BOX};relation["building"]["name"~"^({EXTRA})$"]{BOX};);out geom;',
}
# Malls missing from OpenStreetMap, located by postcode.
BY_POSTCODE = {
    "Jelita Shopping Centre": "278628", "Oasis Terraces": "820681", "Punggol Coast Mall": "829913",
    "Anchorvale Village": "540339", "Hougang Village": "530681", "The Rail Mall": "678040", "Teck Whye Shopping Centre": "680145",
    "Holland Road Shopping Centre": "278967", "DUO Galleria": "189356", "New Bahru": "239351", "CHIJMES": "187996",
    "Woods Square": "737737", "The Grandstand": "287994", "Marina Bay Financial Centre": "018982", "Clarke Quay": "179020",
    "Resorts World Sentosa": "098269", "Cross Street Exchange": "048423", "China Square Central": "048660",
    "Raffles Xchange": "048618", "Dhoby Ghaut Xchange": "238826", "City Gate": "199597", "East Village": "487048",
    "NEWest": "128020", "UE Square": "239917", "Westway": "117867", "KAP Mall": "598332", "Bedok Shopping Complex": "469560",
    "Grantral Mall @ MacPherson": "368242", "Robertson Walk": "237995",
    "Kitchener Complex": "200809", "Kensington Square": "537846", "Hougang Rivercourt": "530377",
    "Dunearn Village": "589472", "Capital Square": "049482", "Pandan Gardens Mall": "600416",
    "Woodlands Glen Shopping Centre": "730573", "Fu Lu Shou Complex": "188425", "Golden Landmark Shopping Complex": "188061",
    "Redhill Mall": "150080", "Empress Mall": "260008", "Balestier Hill Shopping Centre": "300001",
    "Tanglin Shopping Centre": "247909", "Siglap Centre": "455871", "Katong Point": "427664", "Pasir Ris West Plaza": "510735",
    "Woodlands Mart": "730768", "OUE Link": "049325", "Selegie Centre": "188332", "Bendemeer Mall": "330025",
}
RENAME = {"Jewel Changi Basement": "Jewel Changi Airport", "Simei Plaza /Blk 248": "Simei Plaza", "Liat Tower": "Liat Towers",
          "Bukit Timah Shopping Center": "Bukit Timah Shopping Centre", "PARKTOWN": "Parktown", "Great World City": "Great World", "Bugis Plus": "Bugis+",
          "Paya Lebar Quarter Retail Mall": "PLQ Mall", "imall": "iMall"}
NOT_MALLS = {"Duo Residences", "Knightsbridge", "Orchard Building", "Bencoolen", "Old Airport Road Food Centre & Shopping Mall"}

CATS = ["Chinese", "Rice & roast meats", "Noodles", "Hotpot & BBQ", "Seafood", "Malay & Indonesian", "Indian", "Japanese",
        "Korean", "Thai", "Vietnamese", "Western", "Pizza & pasta", "Burgers & fast food", "Vegetarian", "Middle Eastern",
        "Local snacks", "Cafe & bakery", "Dessert", "Bubble tea & drinks", "Food court & kopitiam", "Other"]
STALLS_FROM = len(CATS)  # hawker centre and coffee shop stalls have their own groups, kept apart from restaurants
CATS += ["Chicken rice", "Roast & braised meat", "Mixed rice & porridge", "Noodle stalls", "Fried noodles", "Carrot cake & oyster",
         "Soups & bak kut teh", "Yong tau foo", "Zi char & seafood", "Malay & nasi lemak", "Indian & prata", "Mala & claypot",
         "Satay & BBQ", "Western stalls", "Jap & Korean stalls", "Thai & Viet stalls", "Vegetarian stalls", "Popiah, pau & snacks",
         "Dessert stalls", "Drinks stalls", "Whole coffee shops", "Other stalls"]
C = {c: i for i, c in enumerate(CATS)}
# (cuisine, pattern, what it sells). Read from the shop's name first; first match wins. None = use the matched words.
WORDS = [(C[c], re.compile(p, re.I), h) for c, p, h in [
    ("Food court & kopitiam", r"food ?court|food ?hall|\bkoufu\b|kopitiam|food republic|food junction|food ?fare|cantine by|eating house|coffee ?shop|咖啡店", "Mixed stalls"),
    ("Vegetarian", r"vegetarian|vegan|素食|斋", "Vegetarian food"),
    ("Bubble tea & drinks", r"bubble tea|\bliho\b|gong cha|\bkoi\b|chagee|milksha|playmade|each a cup|r&b tea|chicha|heytea|mixue|奶茶|tiger sugar", "Bubble tea"),
    ("Bubble tea & drinks", r"\bjuice|sugar ?cane|smoothie|\bboost\b|\bdrinks?\b|beverage|饮料|水果", "Drinks and juice"),
    ("Dessert", r"dessert|chendol|cendol|ice ?kachang|tau ?huay|beancurd|bean curd|gelato|ice ?cream|yogurt|yoghurt|llao|cheng tng|ah balling|waffle|甜品|豆花|汤圆", "Desserts"),
    ("Rice & roast meats", r"chicken rice|鸡饭|雞飯", "Chicken rice"),
    ("Rice & roast meats", r"\broast(ed)?\b|char siew|siew mei|烧腊|燒臘|duck rice|鸭饭|braised duck|卤鸭", "Roast meats, duck rice"),
    ("Rice & roast meats", r"economic|mixed (veg|rice)|cai ?png|cai ?fan|菜饭|杂菜|curry rice|咖喱饭|fried rice|claypot rice|煲仔饭", "Rice with dishes"),
    ("Malay & Indonesian", r"nasi lemak|椰浆饭", "Nasi lemak"),
    ("Malay & Indonesian", r"nasi|padang|penyet|satay|warung|mee rebus|ikan bakar|mee soto|\bsoto\b|lontong|malay|indonesia|muslim|makcik|warong|geprek|bakso", None),
    ("Indian", r"biryani|briyani|\broti\b|prata|murtabak|tandoor|thosai|dosa|ananda bhavan|saravana|komala|indian|punjab|masala|印度", None),
    ("Korean", r"korea|bibim|seoul|kimchi|bulgogi|韩国|nene chicken|jinjja|bonchon", "Korean food"),
    ("Japanese", r"ramen|udon|soba|sushi|donburi|tempura|yakitori|izakaya|tonkatsu|omakase|teppanyaki|yakiniku|unagi|\bdon don\b|yoshinoya|ichiban|sukiya|日本", None),
    ("Thai", r"\bthai|tom ?yum|mookata|泰国", "Thai food"),
    ("Vietnamese", r"vietnam|\bpho\b|banh mi|越南", "Vietnamese food"),
    ("Hotpot & BBQ", r"hot ?pot|steamboat|\bmala\b|ma la|麻辣|火锅|haidilao|shabu|barbecue|\bbbq\b|烧烤|xiang guo|香锅", "Hotpot, mala or barbecue"),
    ("Noodles", r"laksa|bak chor mee|wanton|wonton|wan tan|k[uw]a?y teow|hokkien mee|char kway teow|prawn mee|lor mee|ban mian|yong tau foo|yong tau fu|hor fun|kway chap|mee pok|bee hoon|fishball|fish ball|kolo mee|\bnoodles?|[面麵粉]", None),
    ("Seafood", r"seafood|\bcrabs?\b|fish soup|fish head|stingray|oyster|prawn|海鲜|鱼", None),
    ("Local snacks", r"popiah|rojak|carrot cake|chwee kueh|curry puff|old chang kee|\bkueh|\bpau\b|you tiao|toast|dim sum|点心|ya kun|killiney|chee cheong fun|goreng pisang|fritter|薄饼", None),
    ("Pizza & pasta", r"pizza|pasta|trattoria|osteria|ristorante|saizeriya", None),
    ("Burgers & fast food", r"burger|mcdonald|\bkfc\b|subway|jollibee|popeyes|texas chicken|wingstop|long john|shake shack|carl's jr|four fingers|4fingers|fried chicken", None),
    ("Western", r"western|steak|\bgrill|bistro|fish ?& ?co|astons|swensen|jack's place|chicken chop|西餐", "Western food"),
    ("Middle Eastern", r"kebab|shawarma|turkish|\barab(ic|ian)?\b|lebanese", None),
    ("Chinese", r"porridge|congee|粥|bak kut teh|肉骨茶|dumpling|zi char|tze char|煮炒|\bsoup\b|teochew|sichuan|hunan|claypot|crystal jade|din tai fung|paradise dynasty|dian xiao er", None),
    ("Cafe & bakery", r"coffee|cafe|café|bakery|bakes?\b|cake|pastry|starbucks|breadtalk|patisserie|\bbread\b|donut|croissant|\btea\b", None),
]]
# Overture type or OpenStreetMap cuisine -> cuisine, used when the name says nothing.
TYPES = [(C[c], re.compile(p)) for c, p in [
    ("Food court & kopitiam", r"food_court|cafeteria"), ("Vegetarian", r"vegetarian|vegan"),
    ("Bubble tea & drinks", r"bubble_tea|juice|smoothie"), ("Dessert", r"dessert|ice_cream|gelato|yogurt|chocolat|candy|cupcake|confectionery"),
    ("Korean", r"korean"), ("Japanese", r"japanese|sushi|ramen|udon"), ("Thai", r"thai"), ("Vietnamese", r"vietnam"),
    ("Hotpot & BBQ", r"hot_?pot|barbecue"), ("Malay & Indonesian", r"malay|indonesian|halal"), ("Indian", r"indian|bangladesh|pakistan"),
    ("Pizza & pasta", r"pizza|italian|pasta"), ("Burgers & fast food", r"burger|fast_food|chicken_wings|hot_dog|fried_chicken|filipino|sandwich"),
    ("Middle Eastern", r"middle_eastern|turkish|kebab|lebanese|persian|arab|mediterranean"), ("Seafood", r"seafood|fish"), ("Noodles", r"noodle"),
    ("Chinese", r"chinese|cantonese|sichuan|hunan|fujian|dim_sum|dumpling|taiwan|hong_kong|soup"), ("Rice & roast meats", r"^chicken"),
    ("Western", r"western|american|french|steak|european|german|spanish|tapas|mexican|grill|gastropub|bistro|australian|swiss|brazil|greek|diner|salad|international"),
    ("Cafe & bakery", r"cafe|bakery|coffee|tea_room|bagel|donut|pancake|brunch|delicatessen|pastry"),
    ("Local snacks", r"singaporean|local|snack"),
]]
# The same idea for stalls, whose names give the dish away more often, in English, Malay, Chinese or pinyin.
STALL_WORDS = [(C[c], re.compile(p, re.I), h) for c, p, h in [
    ("Whole coffee shops", r"food ?court|eating house|coffee ?shop|food ?house|kedai kopi|咖啡店|餐室", "Mixed stalls"),
    ("Vegetarian stalls", r"vegetarian|vegan|veggie|素食|素|斋|齋|su shi\b", "Vegetarian food"),
    ("Chicken rice", r"chicken rice|nasi ayam|ji ?fan\b|鸡饭|雞飯|鷄飯", "Chicken rice"),
    ("Indian & prata", r"bir?yani|briyani|\broti\b|prata|murtabak|tandoor|tho[sh][ae]i|dosa|appam|indian|punjab|masala|dhaba|tiffin|tiffan|delhi|lahor|mamak|\bmamu\b|sup tulang|vadai|sri lanka|khan\b|印度", "Indian food"),
    ("Popiah, pau & snacks", r"soon kueh|popiah|poh ?pia|薄饼|薄餅|spring ?roll|rojak|啰惹|囉惹|curry puff|tanglin puff|old chang kee|epok|\bpau\b|\bbao\b(?! ?(zai|feng))|包子|生煎|dim ?sum|tim.?sum|点心|點心|xiao long bao|小笼包|小籠包|che+u?ng f[ua]n|肠粉|腸粉|"
     r"chwee ku?eh|水粿|\bkueh|kuih|粿(?!条|條)|you ?tiao|you char|dough stick|油条|goreng pisang|pisang|fried banana|banana fritter|香蕉炸|ota[hk]|toast|kaya|ya kun|putu|bak ?kwa|snack|xiao chi|小吃|fritter|虾饼|蝦餅|hum jin pang|gyoza|dumpling|饺|餃|muah chee|min jiang|pancake|bakery|\bbuns?\b|\bbread|xi de li", "Local snacks"),
    ("Dessert stalls", r"dessert|chendol|cendol|ice ?ka[ck]h?ang|tau ?huay|tau ?huey|dou ?hua|soya ?bean|soy ?fresh|beancurd|bean curd|豆花|豆香|gelato|ice ?cream|yogh?urt|cheng t[ei]ng|清汤$|ah balling|tang ?yuan|汤圆|湯圓|waffle|甜品|糖水|\bcakes?\b(?<!carrot cake)(?<!fish cake)", "Desserts"),
    ("Mixed rice & porridge", r"economic|economy|mixed (veg|rice)|cai ?png|cai ?fan|chai ?fan|za ?cai|菜饭|菜飯|杂菜|雜菜|経?经济|經濟|curry rice|咖喱饭|咖喱飯|rice garden|scissors|chang cheng|porridge|congee|pao ?fan\b|粥|糜|\bmui\b|\bzhou pin\b", "Rice with dishes, or porridge"),
    ("Yong tau foo", r"yong t(au|ou|ow|ao) f[ou]o?|(niang|liang) (dou|tou) ?fu|ampang|酿豆腐|釀豆腐|\btofu\b|tofully", "Yong tau foo"),
    ("Roast & braised meat", r"\broast|char si[eu]w|char siu|siew mei|shao la|烧腊|燒臘|\bduck|鸭|鴨|braised|卤(?!面|麵)|滷(?!面|麵)|soya? sauce chicken|hawker chan|了凡|kway chap|kueh chap|粿汁|猪脚|豬腳|trotter|烧味|燒味|叉烧|ya fan", "Roast or braised meats"),
    ("Malay & nasi lemak", r"nasi|padang|penye[tk]|warung|waroeng|warong|mee rebus|mee siam|mee soto|\bsoto\b|ikan bakar|lontong|malay\b|indonesia|muslim|makcik|mak ?long|geprek|bakso|selera|kampong|kampung|rempah|bumbu|\bayam\b|sambal|rendang|lemaq|lemak|椰浆饭|椰漿飯|\bh(a|)jh?i?\b|pondok|\bmasak", "Malay or Indonesian food"),
    ("Fried noodles", r"char k[wu][ae]y teow|fried k[wu][ae]y|fried kwat|fried guo|kway tiao|炒粿|炒果|hokkien mee|福建面|福建麵|福建炒|fried (hokkien )?(prawn )?(mee|noodle|bee ?hoon)|炒面|炒麵|beehoon buffs|wok hei", "Wok-fried noodles"),
    ("Carrot cake & oyster", r"carrot cake|chai tow|cai tou guo|chye tho?w|菜头粿|菜頭粿|萝卜糕|oyster|orh? ?lua[hk]?|hao jian|蚝煎|蠔煎|蚝|omelett?e", "Carrot cake or oyster omelette"),
    ("Soups & bak kut teh", r"bak ?ku[th]? ?teh|肉骨茶|rou gu cha|fish soup|yu tang|鱼汤|魚湯|鱼片|魚片|sliced fish|fish head bee|pig'?s? organ|猪什|豬什|猪杂|豬雜|mutton soup|yang rou|羊肉|\bsoups?\b|\bsup\b|汤|湯|\btang\b$|herbal|turtle", "Soups"),
    ("Mala & claypot", r"\bma ?la\b|麻辣|香辣|xiang la|xiang guo|香锅|香鍋|hot ?pot|steamboat|火锅|火鍋|spin pot|one pot|claypot|clay pot|sha ?bao|沙煲|煲仔|bao zai|mao cai|冒菜|si ?chuan|四川|川味|川香|chuan chuan|lok ?lok", "Mala, hotpot or claypot"),
    ("Satay & BBQ", r"satay|\bsate\b|沙爹|\bbbq|barbe[cq]ue|烧烤|燒烤|chicken wing|\bwings\b|stingray|grilled fish|烤", "Satay or barbecue"),
    ("Noodle stalls", r"laksa|辣沙|叻沙|bak ?chor|ba chor|肉脞|rou cuo|minced (meat|pork)|wanton|wonton|wan ?tan|云吞|雲吞|one ton|prawn|虾面|蝦麵|lor mee|卤面|ban ?mian|板面|mee hoon k|mian fen|sheng mian|hor ?fun|河粉|mee pok|bee ?hoon|米粉|fish ?balls?|yu ?yuan|鱼圆|魚圓|鱼丸|魚丸|kolo|"
     r"sekfun|beef (noodle|king|house)|牛肉|la ?mian|拉面|拉麵|bi tai|k[wu][ae]y teow|guo tiao|粿条|粿條|noodle|\bmian\b|\bmee\b|[面麵麪]", "Noodles"),
    ("Jap & Korean stalls", r"korea|bibim|seoul|kimchi|bulgogi|韩|韓|ramen|udon|soba|sushi|donburi|\bdon\b|tempura|yakitori|tonkatsu|teppan|pepper lunch|unagi|japan|日本|hakata|hanamaru|maruhachi|sukiya|takoyaki", "Japanese or Korean food"),
    ("Thai & Viet stalls", r"\bthai|tom ?yum|mookata|泰|basil|\bsoi\b|vietnam|viet\b|\bpho\b|b[aá]nh m[iìīý]|越南", "Thai or Vietnamese food"),
    ("Western stalls", r"western|westurn|steak|\bgrill|bistro|fish ?& ?co|astons|chicken chop|西餐|鸡扒|雞扒|鸡排|burger|pizza|pasta|spaghetti|mcdonald|\bkfc\b|subway|jollibee|popeyes|texas chicken|fried chicken|tenderbest|skinny chef|botak jones|kebab|shawarma|turkish|mediterran|mexic|taco|salad|charr|osteria|saizeriya|bagel|amigo's|burnnit", "Western food"),
    ("Zi char & seafood", r"zi ?char|tze ?char|zhi ?char|cze ?char|煮炒|小炒|seafood|海鲜|海鮮|sea food|\bcrabs?\b|蟹|crayfish|fish ?head|鱼头|魚頭|hai ?xian|tai pai tong|大排档|大排檔|大牌档|private kitchen|\bwok\b|小厨|小廚|飯莊|饭庄|菜馆|菜館|curry fish", "Zi char or seafood"),
    ("Drinks stalls", r"coffee|\bkopi|\bcafe|café|cafeteria|咖啡|茶室|\bteh\b|\btea\b|cha shi|sarabat|茶|\bdrinks?\b|beverage|minuman|yin ?pin|饮|飲|juice|sugar ?cane|甘蔗|水果|fruit|smoothie|bubble tea|\bliho\b|\bkoi\b|brew|\bbeer\b|espresso|roaster", "Kopi, tea and drinks"),
    ("Mixed rice & porridge", r"\brice\b|饭|飯", "Rice dishes"),
    ("Chicken rice", r"chicken|鸡|雞|hainan", "Chicken dishes"),
    ("Whole coffee shops", r"^(s-?11|koufu|kopitiam|kimly|broadway|foodfare|happy hawkers|hawkerman)\b|food ?(hub|park|place|paradise|city|loft|fare|republic)|美食中心|lau pa sat|makansutra", "Mixed stalls"),
]]
STALL_TYPES = [(C[c], re.compile(p), h) for c, p, h in [
    ("Vegetarian stalls", r"vegetarian|vegan", "Vegetarian food"), ("Dessert stalls", r"dessert|ice_cream|gelato|yogurt|cupcake", "Desserts"),
    ("Drinks stalls", r"bubble_tea|juice|smoothie|coffee|cafe|tea_room", "Kopi, tea and drinks"), ("Popiah, pau & snacks", r"dim_sum|dumpling|bakery|snack|donut|pastry", "Snacks"),
    ("Jap & Korean stalls", r"korean|japanese|sushi|ramen|udon", "Japanese or Korean food"), ("Thai & Viet stalls", r"thai|vietnam", "Thai or Vietnamese food"),
    ("Mala & claypot", r"hot_?pot|sichuan", "Mala or hotpot"), ("Satay & BBQ", r"barbecue|chicken_wings", "Barbecue"), ("Malay & nasi lemak", r"malay|indonesian|halal", "Malay or Indonesian food"),
    ("Indian & prata", r"indian|bangladesh|pakistan", "Indian food"), ("Noodle stalls", r"noodle", "Noodles"), ("Soups & bak kut teh", r"soup", "Soups"),
    ("Zi char & seafood", r"seafood|fish", "Zi char or seafood"), ("Chicken rice", r"^chicken", "Chicken dishes"),
    ("Western stalls", r"western|american|french|steak|european|german|mexican|grill|burger|pizza|italian|pasta|sandwich|salad|fried_chicken|turkish|kebab|mediterranean|middle_eastern", "Western food"),
    ("Other stalls", r"chinese|cantonese|fujian|taiwan|hong_kong", "Chinese food"),
]]
NOT_FOOD = re.compile(r"\bclosed\b|^moved to|catering|canteen|\bschool\b|\batm\b|\bclinic|pte\.? ltd|supermarket|fairprice|cold storage|sheng siong|7-eleven|cheers|vending|"
                      r"singapore \d{6}|\bmarket$|hawker cent|food cent|market (&|and) food|\bmall$|shopping cent", re.I)
BAR = re.compile(r"(^|_)(bar|pub|lounge|brewery|winery|distillery|speakeasy|beer_garden|internet_cafe|coffee_roastery)$")


def get(url, data=None):
    return urllib.request.urlopen(urllib.request.Request(url, data, {"User-Agent": "food-randomiser-build/1.0"}), timeout=100).read()


def osm(name):
    f = RAW / f"{name}.json"
    if REFRESH or not f.exists():
        for i, url in enumerate(SERVERS * 3):  # one request at a time: these free servers refuse parallel ones
            if i >= len(SERVERS):
                time.sleep(30)
            try:
                raw = get(url, urllib.parse.urlencode({"data": QUERIES[name]}).encode())
                data = json.loads(raw)
                # Overpass reports its own timeouts as a "remark" on a partial 200 response.
                if data.get("remark") or not data["elements"]:
                    raise RuntimeError(data.get("remark") or "empty answer")
                f.write_bytes(raw)
                break
            except Exception as e:
                print(f"{name}: {url} failed: {e}", file=sys.stderr)
        else:
            raise SystemExit(f"::error::Could not download {name}")  # GitHub shows ::error:: lines on the run page
    return json.loads(f.read_text("utf-8"))["elements"]


def gov(dataset):
    """A data.gov.sg file. The link takes a moment to be ready, and the service refuses quick repeats."""
    for wait in (0, 10, 20, 40, 60):
        time.sleep(wait)
        try:
            return get(json.loads(get(GOV_API.format(dataset)))["data"]["url"])
        except Exception as e:
            print(f"{dataset}: {e}", file=sys.stderr)
    raise SystemExit(f"::error::Could not download {dataset}")


def hawkers():
    f = RAW / "hawker.json"
    if REFRESH or not f.exists():
        f.write_bytes(gov("d_4a086da0a5553be1d89383cd90d07ecd"))
    return json.loads(f.read_text("utf-8"))["features"]


def hdb_blocks():
    """Postcode -> [lon, lat] for HDB blocks."""
    f = RAW / "blocks.json"
    if REFRESH or not f.exists():
        blocks = {}
        for b in json.loads(gov("d_16b157c52ed637edd6ba1232e026258d"))["features"]:
            g = b["geometry"]
            ring = g["coordinates"][0] if g["type"] == "Polygon" else g["coordinates"][0][0]
            blocks[b["properties"]["POSTAL_COD"]] = [sum(p[i] for p in ring) / len(ring) for i in (0, 1)]
        f.write_text(json.dumps(blocks), "utf-8")
    return json.loads(f.read_text("utf-8"))


def licence_name(s):
    """'BIG FAMILY PTE LTD' -> 'Big Family'. Capitals stay where a word has no vowels, as in KPT or GHK."""
    if re.search(r"\w@[\w-]+\.\w", s):  # some licences give an email address as the name
        return ""
    n = re.sub(r"\(?\b(private limited|pte\.? ?ltd|llp)\b\.?\)?|\(?\b(mr|unit) ?(no\.?)? ?\d+\b\)?|\(?\b(drinks? )?(stall|counter)\b.*", "", title(s), flags=re.I).strip(" ,.(-")
    if not n and re.search("drink", s, re.I):
        return "Drinks stall"
    return " ".join(w if not re.search("[aeiouy]", w, re.I) else w[0] + w[1:].lower() if w.isupper() else w[0].upper() + w[1:] for w in n.split())


def trade_name(name, licensee):
    """The name on the licence if it says something to a customer, else "". Never a person's own name."""
    n = licence_name(name or "")
    if n.lower() in ("", "na", "n.a", "nil", "tbc"):
        return ""
    dish = any(rx.search(n) for _, rx, _ in STALL_WORDS)
    words = lambda t: set(re.findall(r"\w+", t.lower()))
    if not dish and (re.search(r"\b(pte|private)\b", name, re.I) or words(n) <= words(licensee or "") or words(licensee or "") <= words(n)):
        return ""
    return n


def saved(name, download):
    """Fresh data when it can be had, else the copy in git."""
    f = SAVED / name
    if REFRESH or not f.exists():
        try:
            text = json.dumps(download(), ensure_ascii=False)
            f.parent.mkdir(exist_ok=True)
            f.write_text(text, "utf-8")
        except Exception as e:
            if not f.exists():
                raise SystemExit(f"::error::Could not download {name}: {e}")
            print(f"::warning::Using the saved {name}, the download failed: {e}")
    return json.loads(f.read_text("utf-8"))


def licences():
    """Every licensed coffee shop, food court and hawker stall, from SFA's public register.
    Rows of [name or "", is the shop itself, is in a hawker centre, block and street, units, postcode, licence group].
    SFA allows no commercial reuse without permission. Licensees can be people, so their names are never kept."""
    def download():
        found, rows = {}, []
        for i, kind in enumerate(("Foodcourt", "Coffeeshop/Eating House", "Food Court", "NEA Managed Foodstall")):  # it matches part of the type
            time.sleep(2 if i else 0)
            got = json.loads(get("https://www.sfa.gov.sg/api/track-record/search?" + urllib.parse.urlencode({"biz_trade_description": kind})))["trackRecords"]
            found.update((r["ref_no"], r) for r in got)
        for r in found.values():
            a, kind = title(r["appl_address"]), r["biz_trade_description"]
            shop = kind in ("Coffeeshop/Eating House", "Food Court", "Foodcourt") and r["ref_no"].endswith("000")
            m = re.match(r"0*(\w[\w/-]*) ([^#,]+?)(?= ?#|,| Singapore)", a)
            name = licence_name(r["business_name"] or "") if shop else trade_name(r["business_name"], r["lic_name"])
            if shop and (name.lower() in ("", "na") or not re.search(r"food|coffee|kopi|eating|cafe|pte|ltd|\d", r["business_name"], re.I) and not trade_name(r["business_name"], r["lic_name"])):
                name = ""
            if re.search(r"dormitor|\bcamp\b|prison|\bschool\b|air ?base|naval", a, re.I):
                continue
            rows.append([name, shop, kind == "NEA Managed Foodstall", f"{m[1]} {capwords(m[2])}" if m else "", re.findall(r"#(B?\d{1,2}-[\dA-Z]{1,5})", a),
                         r["postal_cd"], r["ref_no"]])
        assert len(rows) > 15000, "the register looks cut short"
        return rows
    return saved("sfa.json", download)


def budget_meals():
    """Rows of [coffee shop name or "", unit, postcode, budget meals] from BudgetMealGoWhere (Singapore Open Data Licence)."""
    out = []
    for r in saved("budget.json", lambda: json.loads(get("https://www.gowhere.gov.sg/budgetmeal/data/data.csv.json"))["data"]):
        meals = [title(re.sub(r"^\s*\d+\.\s*", "", x)) for x in (r.get("description") or "").split("\n")]
        meals = [x for x in meals if x and not re.match(r"(kopi|teh|hot|iced)\b", x, re.I)]
        name = licence_name(r["name"] or "")
        out.append(["" if name.lower() in ("tbc", "nil", "na") else name, unit_of(r["address"]), r["postalCode"], "; ".join(meals)])
    return out


def overture():
    """Rows of [name, type, confidence, address, postcode, lon, lat, is food, last confirmed, web page] for Singapore."""
    slim, full = RAW / "overture.json", RAW / "overture_full.jsonl"
    if REFRESH or not slim.exists():
        if REFRESH or not full.exists():
            subprocess.run(["overturemaps", "download", "--bbox=103.6,1.2,104.05,1.475", "-f", "geojsonseq", "--type=place", "-o", str(full)], check=True)
        rows = []
        with full.open(encoding="utf-8") as fh:
            for line in fh:
                g = json.loads(line)
                p = g["properties"]
                a = (p.get("addresses") or [{}])[0]
                t = p.get("taxonomy") or {}
                if a.get("country") == "SG" and p.get("operating_status") in (None, "open"):
                    rows.append([p["names"]["primary"], t.get("primary") or "", round(p["confidence"], 2), a.get("freeform") or "",
                                 a.get("postcode") or "", *g["geometry"]["coordinates"], "food_and_drink" in (t.get("hierarchy") or []),
                                 max((s.get("update_time") or "")[:10] for s in p["sources"] if s["dataset"] != "Overture"),
                                 web_page(*(p.get("websites") or []), *(p.get("socials") or [])), g.get("id") or p["id"]])
        slim.write_text(json.dumps(rows, ensure_ascii=False), "utf-8")
        full.unlink()
        Path(f"{full}.state").unlink(missing_ok=True)
    return json.loads(slim.read_text("utf-8"))


def web_page(*urls):
    """The first usable link. These are typed in by strangers, so anything but plain http(s) is dropped."""
    return next((u for u in urls if re.fullmatch(r"https?://[\w-]+(\.[\w-]+)+([/?#:][^\s<>\"]*)?", u or "")), "")


def rings(e):
    if e["type"] == "node":
        return []
    if e["type"] == "way":
        return [[(p["lon"], p["lat"]) for p in e["geometry"]]]
    segs = [[(p["lon"], p["lat"]) for p in m["geometry"]] for m in e.get("members", [])
            if m.get("role") != "inner" and m.get("geometry")]
    out = []
    while segs:  # join the relation's pieces into closed outlines
        r = segs.pop()
        while r[0] != r[-1]:
            for i, s in enumerate(segs):
                if r[-1] in (s[0], s[-1]):
                    r = r + (s if s[0] == r[-1] else s[::-1])[1:]
                    del segs[i]
                    break
            else:
                break
        out.append(r)
    return out


def inside(x, y, r):
    hit = False
    for (a, b), (c, d) in zip(r, r[1:] + r[:1]):
        if (b > y) != (d > y) and x < (c - a) * (y - b) / (d - b) + a:
            hit = not hit
    return hit


def point(e):
    if e["type"] == "node":
        return e["lon"], e["lat"]
    b = e["bounds"]
    return (b["minlon"] + b["maxlon"]) / 2, (b["minlat"] + b["maxlat"]) / 2


def metres(x1, y1, x2, y2):
    return hypot((x1 - x2) * cos(radians(1.35)), y1 - y2) * 111320


def title(s):
    return " ".join(s.split())


def classify(name, kind, stall=False):
    """(cuisine index, short description of what they sell)"""
    if stall:
        for c, rx, hint in STALL_WORDS:
            m = rx.search(name)
            if m:  # name the dish itself when it is in plain English or Malay
                w = m[0].strip().lower()
                return c, hint if not w.isascii() or len(w) < 5 or " " not in w else w[0].upper() + w[1:]
        return next(((c, hint) for c, rx, hint in STALL_TYPES if rx.search(kind)), (C["Other stalls"], ""))
    for c, rx, hint in WORDS:
        m = rx.search(name)
        if m:
            h = hint or m[0].strip().lower()
            return c, (h[0].upper() + h[1:]) if h.isascii() else CATS[c]
    for c, rx in TYPES:
        if rx.search(kind):
            words = re.sub(r"_(restaurant|shop|stand)$", "", kind.split(";")[0]).replace("_", " ").strip()
            return c, words[:1].upper() + words[1:]
    return C["Other"], "Asian food" if "asian" in kind else ""


CHAINS = re.compile(r"mcdonald|\bkfc\b|burger king|pizza hut|domino|subway|\bmos\b|jollibee|texas chicken|popeyes|long john|canadian pizza|saizeriya|"
                    r"restaurant|bistro|bakery|cafe|café|boulangerie|餐馆|菜馆", re.I)


def is_stall(name, kind):
    """Does this sound like a coffee shop stall, not a shop of its own under the same block?"""
    if kind in ("food_court", "food_truck_stand", "food_stand"):
        return True
    not_stalls = {C["Drinks stalls"], C["Dessert stalls"], C["Whole coffee shops"]}
    dish = next((c for c, rx, _ in STALL_WORDS if rx.search(name)), None)
    return dish is not None and dish not in not_stalls and not CHAINS.search(name) and not re.search("bakery|cafe|donut|pastry", kind)


def stall_id(source):
    """A short ID for votes, from the licence number or the map's own ID, so it survives a change of name."""
    return hashlib.sha256(source.encode()).hexdigest()[:10]


def key(name, venue=""):
    """Spelling-insensitive form used to spot the same shop in two sources."""
    s = name.lower().replace(venue.lower(), " ") if venue else name.lower()
    s = re.sub(r"\(.*?\)|@.*|\bsingapore\b|\brestaurant\b|\bthe\b|&|\band\b", " ", s)
    return re.sub(r"[\W_]+", "", s) or re.sub(r"[\W_]+", "", name.lower())


def hawker_name(s):
    """'Old Airport Road Blk 51 (51 Old Airport Road Food Centre)' -> the name people use."""
    m = re.fullmatch(r"(.*?)\s*\((.*)\)", title(s))
    n = (m[2].split("/")[0] if "Blk" in m[1] else m[1]) if m else title(s)
    return n if re.search(r"market|cent(re|er)|makan|hawker", n, re.I) else n + " Hawker Centre"


def plain(s):
    """Lower-case words without accents or punctuation, for matching closed.txt."""
    s = unicodedata.normalize("NFKD", s.lower().replace("\u2019", "'"))
    return " ".join(re.findall(r"\w+", "".join(c for c in s if not unicodedata.combining(c)).replace("'", "")))


def closed_list():
    out = []
    for line in (ROOT / "closed.txt").read_text("utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            name, _, venue = line.partition("|")
            out.append((plain(name), plain(venue)))
    return out


def is_closed(name, venue, closed):
    n = plain(name).removeprefix("the ") + " "
    return any(n.startswith(c + " ") and v in ("", plain(venue)) for c, v in closed)


def unit_of(addr):
    m = re.search(r"\b(B?\d{1,2}-[\dA-Z]{1,5})\b", addr)
    return m[1] if m else ""


def drop_replaced(food):
    """Where a mall unit is listed under two or three names, drop the doubtful ones if another is near certain."""
    units = defaultdict(list)
    for k, f in food.items():
        if f[3]:
            units[f[3]].append(k)
    gone = [k for ks in units.values() if 2 <= len(ks) <= 3 and all(food[k][1] != C["Food court & kopitiam"] for k in ks)
            and max(food[k][4] for k in ks) >= 0.95 for k in ks if food[k][4] < 0.9]
    for k in gone:
        del food[k]
    return len(gone)


class Venue:
    def __init__(self, name, kind, x, y, codes=(), outline=(), stalls=0, unit="", web="", addr="", blank=False, exact=True, sid=""):
        self.name, self.kind, self.x, self.y, self.stalls = name, kind, x, y, stalls
        self.unit, self.web, self.addr, self.blank, self.exact, self.sid = unit, web, addr, blank, exact, sid
        self.codes, self.outline, self.food = set(codes), list(outline), {}


PLAIN_WORDS = set("the and of by at in sg singapore food foods stall kitchen restaurant cafe house corner delight delights cuisine cooked local traditional "
                  "famous original authentic special hainanese teochew hokkien cantonese hakka chinese muslim halal pte ltd kee ji "
                  "ang mo kio batok bedok bishan bugis bukit changi choa chu kang clementi geylang hougang jurong kallang katong marina merah novena "
                  "orchard panjang pasir ris payoh punggol queenstown seletar sembawang sengkang serangoon tampines timah toa woodlands yishun "
                  "north south east west central square point street road avenue lorong plaza singapura century hong kong whampoa mall city market".split())


def own_words(name):
    """The words that are this stall's own name, without dishes, places and filler: 'Ah Tai Hainanese Chicken Rice' -> ah, tai."""
    for _, rx, _ in STALL_WORDS:
        name = rx.sub(" ", name)
    return [w for w in re.findall(r"[a-z]+", name.lower().replace("'", "").replace("\u2019", "")) if w not in PLAIN_WORDS]


def same_stall(a, b):
    """Whether two entries at one place are one stall. Entries are [name, cuisine, hint, unit, ...]."""
    if key(a[0]) == key(b[0]):
        return True
    vague = (C["Other"], C["Other stalls"])
    if a[1] != b[1] and a[1] not in vague and b[1] not in vague:
        return False
    if re.findall(r"\d+", a[0]) and re.findall(r"\d+", b[0]) and re.findall(r"\d+", a[0]) != re.findall(r"\d+", b[0]):
        return False
    first = [re.findall(r"[a-z]+", re.sub(r"\bthe\b|['\u2019]", "", n[0].lower()))[:1] for n in (a, b)]
    x, y = own_words(a[0]), own_words(b[0])
    if not x or not y:
        return False
    if first[0] == first[1] and (set(x) <= set(y) or set(y) <= set(x)):
        both = set(x) & set(y)
        return len("".join(both)) >= (5 if len(both) > 1 else 6)
    x, y = "".join(x), "".join(y)
    return min(len(x), len(y)) >= 6 and SequenceMatcher(None, x, y).ratio() >= 0.85  # Boon Kuang, Boon Kwang


def merge_doubles(v):
    """Joins map listings to the stall they describe. Never two licensed stalls, nor two different units.
    In a coffee shop every stall has the shop's unit, so there the unit says nothing."""
    joined = []
    for k, a in list(v.food.items()):
        if a[6]:
            continue
        fits = [b for b in v.food.values() if b is not a and (v.kind == 2 or not (a[3] and b[3]) or a[3] == b[3]) and same_stall(a, b)]
        fits = [b for b in fits if b[6]] or fits
        if len(fits) != 1:  # none, or no way to tell which
            continue
        b = fits[0]
        joined.append((v.name, a[0], a[3], b[0], b[3]))
        if b[1] in (C["Other"], C["Other stalls"]):
            b[1:3] = a[1:3]
        b[0], b[3], b[4], b[5] = b[0] if b[6] else max(a[0], b[0], key=len), b[3] or a[3], max(a[4], b[4]), b[5] or a[5]
        del v.food[k]
    return joined


def main():
    sys.stdout.reconfigure(encoding="utf-8")  # shop names include Chinese, which a Windows log file rejects
    RAW.mkdir(exist_ok=True)
    food, extra, places = osm("food"), osm("extra"), overture()
    is_mall = lambda e: e["tags"].get("shop") == "mall"
    at_code = defaultdict(list)
    for p in places:
        if len(p[4]) == 6:
            at_code[p[4]].append((p[5], p[6]))
    mid = lambda v: sorted(v)[len(v) // 2]
    centre = lambda pts: (mid([a for a, _ in pts]), mid([b for _, b in pts]))

    malls = {}
    for e in [e for e in food if is_mall(e)] + extra:
        n = title(e["tags"].get("name:en") or e["tags"]["name"])
        n = RENAME.get(n, n)
        if n in NOT_MALLS:
            continue
        v = malls.setdefault(n.lower(), Venue(n, 0, *point(e)))
        v.outline += rings(e)
        if re.fullmatch(r"\d{6}", e["tags"].get("addr:postcode", "")):
            v.codes.add(e["tags"]["addr:postcode"])
    for n, code in BY_POSTCODE.items():
        v = malls.setdefault(n.lower(), Venue(n, 0, *centre(at_code[code])))
        v.codes.add(code)
    venues = list(malls.values())

    centres = [Venue(hawker_name(f["properties"]["NAME"]), 1, *f["geometry"]["coordinates"][:2], [f["properties"]["ADDRESSPOSTALCODE"] or ""],
                     stalls=f["properties"]["NUMBER_OF_COOKED_FOOD_STALLS"] or 0)
               for f in hawkers() if f["properties"]["STATUS"] != "Under Construction"]
    # The official file lags behind openings, so add newer centres that volunteers have mapped.
    for e in food:
        n = title(e["tags"].get("name:en") or e["tags"].get("name", ""))
        x, y = point(e)
        if e["tags"].get("amenity") == "food_court" and re.search(r"hawker cent|(market|food cent).*food cent", n, re.I) \
                and all(metres(x, y, v.x, v.y) > 200 for v in centres):
            print("newer hawker centre:", n)
            centres.append(Venue(n, 1, x, y, [e["tags"].get("addr:postcode", "")]))
    venues += centres

    # A postcode belongs to a mall when most places using it stand inside the mall's outline.
    boxes = [(v, r, min(x for x, _ in r), max(x for x, _ in r), min(y for _, y in r), max(y for _, y in r)) for v in venues for r in v.outline]
    boxes.sort(key=lambda b: (b[3] - b[2]) * (b[5] - b[4]))  # smallest first, so the most specific outline wins
    def outline_at(x, y):
        return next((v for v, r, x0, x1, y0, y1 in boxes if x0 <= x <= x1 and y0 <= y <= y1 and inside(x, y, r)), None)
    taken = {c for v in venues for c in v.codes}
    for code, pts in at_code.items():
        if code not in taken and len(pts) >= 4:
            v, k = Counter(outline_at(x, y) for x, y in pts).most_common(1)[0]
            if v and k >= 0.6 * len(pts):
                v.codes.add(code)
    by_code = defaultdict(list)
    for v in venues:
        for c in v.codes - {""}:
            by_code[c].append(v)

    def home(x, y, code):
        near = [v for v in by_code.get(code, []) if metres(x, y, v.x, v.y) < 400]
        if near:
            return max(near, key=lambda v: (v.kind, -metres(x, y, v.x, v.y)))  # a hawker centre beats the mall around it
        v = outline_at(x, y)
        if v:
            return v
        v = min(centres, key=lambda v: metres(x, y, v.x, v.y))
        return v if metres(x, y, v.x, v.y) < 35 else None

    # Shops nobody has confirmed for a year, or that Overture doubts still exist, are often closed.
    # Not so for hawker stalls, which rarely update a listing, so those only go when something says they closed.
    year_ago = str(date.fromisoformat(max(p[8] for p in places)) - timedelta(days=365))
    closed, shut = closed_list(), set()
    rows = [(title(p[0]), p[1], p[3], p[4], p[5], p[6], p[2], p[9], p[2] < 0.7 or p[8] < year_ago, stall_id(p[10])) for p in places
            if p[7] and p[2] >= 0.55 and not BAR.search(p[1])]
    for e in food:
        t = e["tags"]
        if not is_mall(e) and (t.get("amenity") in ("restaurant", "cafe", "fast_food", "food_court") or t.get("shop") in ("bakery", "bubble_tea", "pastry", "confectionery")):
            if "name" not in t:
                continue
            kind = "food_court" if t.get("amenity") == "food_court" else t.get("cuisine") or t.get("shop") or t["amenity"]
            rows.append((title(t.get("name:en") or t["name"]), kind, t.get("addr:unit", ""), t.get("addr:postcode", ""), *point(e), 0.9,
                         web_page(t.get("website"), t.get("contact:website"), t.get("contact:facebook")), False, stall_id(f"osm {e['type']} {e['id']}")))
    names = {key(v.name) for v in venues}

    # Coffee shops and food courts outside malls and hawker centres, then every licensed stall.
    blocks, register = hdb_blocks(), licences()
    def spot(code):
        return blocks.get(code) or at_code.get(code) and centre(at_code[code])
    shops, at_unit, by_ref, lost = [], {}, {}, 0
    for name, is_shop, _, addr, units, code, ref in register:
        if not is_shop or NOT_FOOD.search(name) or is_closed(name, "", closed):
            continue
        at = spot(code)
        if not at:
            lost += 1
            continue
        v = home(*at, code)
        if v and v.kind == 0:  # a mall's food court is one of the mall's places, and its stalls are listed there too
            v.food.setdefault(key(name or "Food court"), [name or "Food court", C["Food court & kopitiam"], "Mixed stalls", "#" + units[0] if units else "", 1, "", True, stall_id(ref)])
        v = v or next((at_unit[code, u] for u in units if (code, u) in at_unit), None)
        if not v:
            v = Venue(name or "Coffee shop", 2, *at, [code], unit=units[0] if units else "", addr=("Blk " if code in blocks else "") + addr, blank=not name, exact=False, sid=stall_id(ref))
            shops.append(v)
        by_ref[ref[:-3]] = v
        at_unit.update(((code, u), v) for u in units if v.kind == 2)
    at_block = defaultdict(list)
    for v in shops:
        for c in v.codes:
            at_block[c].append(v)
    meals = {}
    for name, unit, code, text in budget_meals():
        v = at_unit.get((code, unit)) or (at_block[code][0] if len(at_block[code]) == 1 else None)
        if v:
            meals[id(v)] = text
            if name:  # what the sign says, where the licence often has a company
                v.name, v.blank = name, False

    used = set()
    for i, (name, kind, addr, code, x, y, conf, web, doubtful, sid) in enumerate(rows):
        if doubtful or kind != "food_court" and classify(name, "")[0] != C["Food court & kopitiam"] or NOT_FOOD.search(name) or len(name) > 70 or home(x, y, code):
            continue
        unit = unit_of(addr)
        near = [v for v in shops if metres(x, y, v.x, v.y) < (30 if v.exact else 60) or code and code in v.codes]
        near = [v for v in near if not (unit and v.unit and unit != v.unit)]
        if near:
            used.add(i)
            v = min(near, key=lambda v: (v.unit != unit, metres(x, y, v.x, v.y)))
            v.web = v.web or web
            if v.blank:
                v.name, v.blank = name, False
            if not v.exact:  # we only had the block
                v.x, v.y, v.exact = x, y, True
    for v in shops:
        base = key(v.name)
        # "Kimly Coffeeshop" alone could be any of seventy, so add the address unless the name already has the block number.
        block = re.search(r"\d+\w*", v.addr)
        if block and block[0].lower() not in v.name.lower():
            v.name += ", " + v.addr
        v.food[base] = [v.name, C["Whole coffee shops"], "Budget meals: " + meals[id(v)] if meals.get(id(v)) else "Mixed stalls", "#" + v.unit if v.unit else "", 1, v.web, True, v.sid]
    venues += shops

    orphans = 0
    for name, is_shop, is_hawker, _, units, code, ref in register:
        if is_shop:
            continue
        at = spot(code)
        if is_hawker:
            v = next((v for v in by_code.get(code, []) if v.kind), None) or at and min(centres, key=lambda v: metres(*at, v.x, v.y))
            v = v if v and (code in v.codes or metres(*at, v.x, v.y) < 150) else None
        else:
            v = by_ref.get(ref[:-3]) or next((at_unit[code, u] for u in units if (code, u) in at_unit), None) or at and home(*at, code) \
                or (at_block[code][0] if len(at_block[code]) == 1 else None)
        if not v:
            orphans += 1
            continue
        if v.kind == 2:
            v.stalls += 1
        if name and not is_closed(name, v.name, closed):
            unit, (c, hint) = "#" + units[0] if units else "", classify(name, "", True)
            if v.kind == 2 and key(name) in v.food and CATS[c] in ("Drinks stalls", "Whole coffee shops", "Other stalls"):
                continue  # the operator's own stall, under the coffee shop's name
            v.food.setdefault(f"{key(name)}|{unit}", [name, c, hint, unit, 1, "", True, stall_id(ref)])
    print(f"register: {len(register)} licences, {lost} shops not located, {orphans} stalls without a listed coffee shop")

    def stall_in(name, kind, x, y, unit, code):
        """The coffee shop a listing belongs to, when it gives no unit number that says otherwise.
        Pinned right on one, it is nearly always a stall. Further off, only if it sounds like a stall."""
        ok = lambda v: not (unit and v.unit and unit != v.unit)
        dist = lambda v: metres(x, y, v.x, v.y)
        v = min((v for v in shops if v.exact and abs(v.x - x) < .0003 and abs(v.y - y) < .0003 and ok(v)), key=dist, default=None)
        stall = is_stall(name, kind)
        if v and dist(v) < (25 if stall else 12):
            return v
        return min(at_block[code], key=dist, default=None) if stall and code and not unit else None

    moved_on = 0
    street = {}
    for i, (name, kind, addr, code, x, y, conf, web, doubtful, sid) in enumerate(rows):
        if i in used or NOT_FOOD.search(name) or key(name) in names or len(name) > 70:
            continue
        unit = unit_of(addr)
        v = home(x, y, code) or at_unit.get((code, unit)) or stall_in(name, kind, x, y, unit, code)
        if doubtful and not (v and v.kind):
            continue
        if is_closed(name, v.name if v else "", closed):
            shut.add(name)
            continue
        # In a hawker centre "food court" only means "a stall", so it says nothing about the cuisine.
        c, hint = classify(name, "" if v and v.kind and kind == "food_court" else kind, bool(v and v.kind))
        if v:
            k = key(name, v.name)
            # The same shop often appears with and without a suffix, e.g. "Jollibee" and "Jollibee Waterway Point".
            unit = "#" + unit if unit else ""
            same = next((o for o, f in v.food.items() if (v.kind == 2 or not (unit and f[3]) or unit == f[3])
                         and (o == k or min(len(o), len(k)) >= 5 and (o.startswith(k) or k.startswith(o)))), None)
            now = v.kind == 1 and unit and next((f for f in v.food.values() if f[3] == unit and f[6]), None)
            if same is None and now:  # a hawker unit holds one stall, and the register says who is there now
                if now[1] == c:
                    now[0], now[5] = max(now[0], name, key=len), now[5] or web
                else:
                    moved_on += 1
            elif same is None:
                v.food[k if k not in v.food else f"{k}|{unit}"] = [name, c, hint, unit, conf, web, False, sid]
            else:
                old = v.food[same]
                old[3], old[4] = old[3] or unit, max(old[4], conf)
                old[5] = old[5] or web
                if old[1] in (C["Other"], C["Other stalls"]):
                    old[1:3] = c, hint
        elif conf >= 0.75:
            street.setdefault((key(name), round(x, 3), round(y, 3)), [name, c, hint, round(y, 5), round(x, 5), web, sid])

    print("on closed.txt:", sorted(shut), "\nhawker units with a newer tenant:", moved_on, "\nmall units with a newer tenant:", sum(drop_replaced(v.food) for v in venues if v.kind == 0))
    doubles = [d for v in venues for d in merge_doubles(v)]
    print("same stall listed twice:", len(doubles))
    # Elsewhere there is only the pin: a listing goes if a similar name stands within 40 m, in a stall list or on the street.
    grid, kept, cell = defaultdict(list), {}, lambda x, y: (round(x / .0005), round(y / .0005))
    for v in venues:
        if v.kind:
            grid[cell(v.x, v.y)] += [(v.x, v.y, f) for f in v.food.values()]
    for k, f in sorted(street.items(), key=lambda kf: -len(kf[1][0])):
        x, y = f[4], f[3]
        a = [*f[:3], ""]
        i, j = cell(x, y)
        twin = next((b for dx in (-1, 0, 1) for dy in (-1, 0, 1) for bx, by, b in grid[i + dx, j + dy] if metres(x, y, bx, by) < 40 and same_stall(a, b)), None)
        if twin:
            doubles.append(("elsewhere", f[0], "", twin[0], twin[3]))
        else:
            kept[k] = f
            grid[i, j].append((x, y, a))
    street = {k: f for k, f in street.items() if k in kept}
    print("with those elsewhere:", len(doubles))
    (RAW / "doubles.json").write_text(json.dumps(doubles, ensure_ascii=False, indent=0), "utf-8")
    venues.sort(key=lambda v: v.name.lower())
    dump = lambda rs: "[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in rs) + "\n]"
    head = "// Generated by tools/build_data.py from Overture Maps (CDLA-Permissive 2.0), OpenStreetMap (ODbL), SFA, HDB, NEA and GovTech.\n"
    foods = [[i, *f[:4], f[5], f[7]] for i, v in enumerate(venues) for f in sorted(v.food.values(), key=lambda f: f[0].lower())]
    (ROOT / "data.js").write_text(
        head + f"const CATS = {json.dumps(CATS)};\nconst STALLS_FROM = {STALLS_FROM}; // groups from here on are hawker and coffee shop stalls\n// name, 0 mall / 1 hawker centre / 2 coffee shop, lat, lon, official stall count\n"
        f"const VENUES = {dump([v.name, v.kind, round(v.y, 5), round(v.x, 5), v.stalls] for v in venues)};\n"
        f"// venue, name, cuisine, sells, unit, web page, ID\nconst FOOD = {dump(foods)};\n", "utf-8")
    (ROOT / "shops.js").write_text(head + f"// name, cuisine, sells, lat, lon, web page, ID\nconst SHOPS = {dump(street.values())};\n", "utf-8")
    # Phones keep files for a while. A new address for new data stops an old copy being used with a newer page.
    page = (ROOT / "index.html").read_text("utf-8")
    for f in ("data.js", "shops.js"):
        page = re.sub(re.escape(f) + r"(\?v=\w+)?\"", f + "?v=" + hashlib.sha256((ROOT / f).read_bytes()).hexdigest()[:10] + '"', page)
    (ROOT / "index.html").write_text(page, "utf-8", newline="\n")

    for kind, label in enumerate(("malls", "hawker centres", "coffee shops")):
        vs = [v for v in venues if v.kind == kind]
        print(f"{len(vs)} {label}, {sum(len(v.food) for v in vs)} places; empty: {[v.name for v in vs if not v.food]}")
    print(len(street), "elsewhere;", {CATS[c]: k for c, k in Counter(f[2] for f in foods).most_common()})
    # Self-check: a broken source or match rule shows up as one of these falling short.
    size = {v.name: len(v.food) for v in venues}
    ids = [f[6] for f in foods + list(street.values())]
    assert len(set(ids)) == len(ids) and all(re.fullmatch("[0-9a-f]{10}", i) for i in ids), Counter(ids).most_common(3)
    assert size["VivoCity"] > 80 and size["ION Orchard"] > 50, (size["VivoCity"], size["ION Orchard"])
    assert len(register) > 15000 and len(shops) > 900 and len(centres) >= 115 and len(foods) > 8000
    assert is_closed("Privé Café", "x", [("prive", "")]) and not is_closed("Privet", "x", [("prive", "")])
    assert web_page("", None, "javascript:alert(1)", "https://a.sg/menu") == "https://a.sg/menu" and web_page("https://") == ""
    assert is_closed("The Kith", "ION", [("kith", "ion")]) and not is_closed("Kith", "nex", [("kith", "ion")])
    stall = lambda n, k="": CATS[classify(n, k, True)[0]]
    for n, want in {"Bai Nian Niang Dou Fu": "Yong tau foo", "Xing Ji Rou Cuo Mian": "Noodle stalls", "Hock Kee Fried Carrot Cake": "Carrot cake & oyster",
                    "Ah Huat Coffee Stall": "Drinks stalls", "Tian Tian Hainanese Chicken Rice": "Chicken rice", "阿泉蚝煎": "Carrot cake & oyster",
                    "Haji Mee Soto": "Malay & nasi lemak", "Yuvaan Indian Muslim Food": "Indian & prata", "Mei Nv 卤面": "Noodle stalls", "Hock Heng Delights": "Other stalls"}.items():
        assert stall(n) == want, (n, stall(n))
    assert page.count("?v=") == 2 and is_stall("Ah Huat Prawn Noodle", "restaurant") and not is_stall("KFC", "fast_food_restaurant") and not is_stall("Toast Box", "cafe")
    assert trade_name("TAN AH KOW", "TAN AH KOW") == "" and trade_name("DUCK RICE", "TAN AH KOW") == "Duck Rice" and trade_name("Ah Kow (Mr 3)", "X") == "Ah Kow" and trade_name("DUCKRICE@GMAIL.COM", "X") == ""
    assert not [f for f in foods if re.search(r"\w@[\w-]+\.\w", str(f[1]))], "an email address is in the data"
    one = lambda a, b, c="Chicken rice", d="Chicken rice": same_stall([a, C[c]], [b, C[d]])
    assert one("Ah Tai Hainanese Chicken Rice", "Ah Tai Chicken Rice") and one("En Hiang", "Eng Hiang Beverages", "Other stalls", "Drinks stalls")
    assert not one("Ah Tai Chicken Rice", "Tian Tian Chicken Rice") and not one("Chicken Rice", "Ah Tai Chicken Rice") and not one("Stall 12 Rice", "Stall 13 Rice")
    assert not one("Sushi Express", "Delibow Express", "Other stalls") and not one("Saizeriya - Marina Square", "Kuofu Marina Square", "Other") and one("Boon Kuang Fishball Noodle", "Boon Kwang Fishball Noodle")
    test = Venue("x", 1, 0, 0)
    test.food = {n: [n, C["Chicken rice"], "", u, 1, "", lic, n] for n, u, lic in (("Ah Tai Chicken Rice", "#01-07", True), ("Ah Tai Hainanese Chicken Rice", "", False), ("Ah Tai Rice", "#01-09", False))}
    assert len(merge_doubles(test)) == 1 and len(test.food) == 2
    assert licence_name("DRINKS STALL") == "Drinks stall" and licence_name("BIG FAMILY") == "Big Family"
    assert classify("Tian Tian Hainanese Chicken Rice", "")[1] == "Chicken rice" and classify("X", "thai_restaurant") == (C["Thai"], "Thai")


if __name__ == "__main__":
    main()
