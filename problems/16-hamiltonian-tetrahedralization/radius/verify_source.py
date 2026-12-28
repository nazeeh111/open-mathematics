"""Compare the actual typesetting source with the finite input and drawings."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import re
import runpy

if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")

home = Path(__file__).resolve().parent
paper = (home.parent/"repair-radius.tex").read_text()
data = json.loads((home/"overlap.json").read_text())
model = runpy.run_path(str(home/"replay.py"))
routes = model["ROUTES"]
key = model["key"]
v = data["g"]

# The two seed coordinate tables, the apex and the two orders.
rows = {}
for line in paper.splitlines():
    if re.fullmatch(r'\$.\$ & -?\d+ & -?\d+ & -?\d+ & -?\d+ \\\\',line):
        name,*row = line[:-2].split('&')
        assert name[1] not in rows
        rows[name[1]] = list(map(int,row))
assert rows == {q:r for q,r in v.items() if q not in 'pabcXYZw'}
assert 'p=(0,0,0,1)' in paper and v['p']==[0,0,0,1]
for j in range(4):
    line = paper.split(" &a&b&c&X&Y&Z&w")[1].splitlines()[j+1]
    assert list(map(int,line[3:].split("\\")[0].split("&"))) == [v[x][j] for x in "abcXYZw"]
orders = re.findall(r"\\begin\{verbatim\}(.*?)\\end\{verbatim\}",paper,re.S)
assert [t.split() for t in orders] == [data["cycle"],data["full"]]
tip_table = paper.split(r'\label{guards}')[1].split(r'\end{array}')[0]
tips = {key(e):x for e,x in re.findall(r'^(\w\w)&(\w)&',tip_table,re.M)}
assert tips == model["TIPS"]

# The replacement disk, its two rings and its five sets of routes.
h = model["cap_data"]()
heights = re.search(r"at heights \$(-?\d+),(-?\d+)\$",paper)
assert heights
for ring,height in zip(("012345","6789AB"),map(int,heights.groups())):
    assert all(h[x][2:]==(height,1) for x in ring)
    text = paper.split(" &"+"&".join(ring))[1].splitlines()
    for j in range(2):
        row = text[j+1].split("\\")[0].split("&")[1:]
        assert list(map(int,row)) == [h[x][j] for x in ring]
for x in "uv":
    xyz = re.search(x+r"=\((-?\d+),(-?\d+),(-?\d+)\)",paper)
    assert xyz and tuple(map(int,xyz.groups()))+(1,)==h[x]
table = paper.split('Ports & Triangles in order')[1].split(r'\bottomrule')[0]
expected = {pair:route for _,paths in routes.values() for pair,route in paths}
actual = {}
for pair,words in re.findall(r'^(\d\d|  ) & \\texttt\{(.*?)\}',table,re.M):
    if pair.strip():
        assert pair not in actual
        current = pair
        actual[current] = []
    actual[current].extend(words.split())
assert actual == {key:words.split() for key,words in expected.items()}

# Coordinates of the left figure are the image of (x,y) under
# (2x+3y/4,7y/10). The right figure enlarges the two intersecting lines.
figs = re.findall(r"\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}",paper,re.S)
assert len(figs)==4
def coordinates(text,prefix=""):
    pat = r'\\coordinate \('+prefix+r'(.)\) at \(([-.\d]+),([-.\d]+)\);'
    return {x:(F(a),F(b)) for x,a,b in re.findall(pat,text)}

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

left,right = figs[0].split(r'\end{scope}')[:2]
sites = coordinates(left)
assert set(sites)==set("abcXYZw")
proj = {}
for x,(u,w) in sites.items():
    i,j,k,_ = v[x]
    proj[x] = F(i,k),F(j,k)
    assert u==F(8*i+3*j,4*k) and w==F(7*j,10*k)
assert coordinates(right)=={x:proj[x] for x in "XbY"}
a,b,c,d = re.search(r'\\fill \(\{(\d+)/(\d+)\},\{(-?\d+)/(\d+)\}\)',right).groups()
z = F(int(a),int(b)),F(int(c),int(d))
for x,y in ("aY","Xw"):
    assert orient(proj[x],proj[y],z)==0
    assert min(proj[x][0],proj[y][0]) < z[0] < max(proj[x][0],proj[y][0])
arrows = re.findall(r'->\] \((.)\)--\(([-.\d]+),([-.\d]+)\) node\[\w+\] \{to \$(.)\$\}',right)
assert len(arrows)==2
for x,a,b,y in arrows:
    assert orient(proj[x],(F(a),F(b)),proj[y])==0

# Figure 2 gives the adjacency of the fixed five triangles and their neighbors.
core = model["CORE"]
diag = figs[1]
nodes = dict(re.findall(r'\\node\[(?:tri|miss)\] \((.)\) at .*? \{\$(\w{3})\$\}',diag))
assert {key(t) for t in nodes.values()}==core
inside = [key(e) for e in re.findall(r'--node\[(?:right|below)\] \{\$(..)\$\}',diag)]
_,inc = model["dual"](core)
assert set(inside)=={e for e,faces in inc.items() if len(faces)==2}
branches = {key(e):x for x,e in re.findall(r'[-.\d]+/[-.\d]+/(\w)/(\w\w)',diag)}
for x,e in [("4","aX"),("k","Yw")]:
    assert "$"+x+"$" in diag and "$"+e+"$" in diag
    branches[key(e)] = x
assert branches==tips

# In Figure 3 all 35 edges, both paths and the plane embedding
# are checked directly. Adjacent triangles must lie on opposite sides.
cap = figs[2].split(r'\coordinate (h1)')[1]
cap = r'\coordinate (h1)'+cap
pos = coordinates(cap,'h')
faces = actual["01"]+actual["23"]
_,inc = model["dual"](faces)
edges = cap.split(r'\foreach \i/\j in {')[1].split("}")[0]
assert {key(x.strip().replace("/","")) for x in edges.split(",")} == set(inc)
assert set(pos)==set(h)
for (a,b),owners in inc.items():
    if len(owners)==2:
        c,d = [next(iter(set(f)-{a,b})) for f in owners]
        assert orient(pos[a],pos[b],pos[c])*orient(pos[a],pos[b],pos[d])<0
for e,f in combinations(inc,2):
    if set(e)&set(f):
        continue
    a,b,c,d = [pos[x] for x in e+f]
    assert orient(a,b,c)*orient(a,b,d)>=0 or orient(c,d,a)*orient(c,d,b)>=0
drawn = re.findall(r'\\draw\[very thick\](.*?);',cap,re.S)
assert len(drawn)==2
for pair,path in zip(("01","23"),drawn):
    i,j = map(int,pair)
    turns = [key(a+b) for a,b in re.findall(r'\(h(.)\)!\.5!\(h(.)\)',path)]
    assert turns[0]==key(model["PORTS"][i]) and turns[-1]==key(model["PORTS"][j])
    assert [key(set(a+b)) for a,b in zip(turns,turns[1:])]==actual[pair]


# Check which of the five consecutive sides at U are used in each routing.
def route_marks(pairs):
    edges = set()
    for pair in pairs:
        words = actual[pair]
        edges.update(key(model["PORTS"][int(i)]) for i in pair)
        edges.update(key(set(x)&set(y)) for x,y in zip(words,words[1:]))
    return edges

systems = [("12",),("13",),("03",),("01","23")]
bits = ["".join(str(int(key(e) in route_marks(pairs))) for e in ("1u","12","17","16","10"))
        for pairs in systems]
assert "&".join(bits) in paper.split(r'\label{records}')[1].split(r'\end{array}')[0]

# Figure 4 has two alternating arcs at s=1. The endpoints of every arc
# segment and the numbers printed on the two rows are checked here.
diagram = figs[3]
for row,ids in [("b",range(1,9)),("x",range(2,9))]:
    expected = ",".join(f"{j}/{min(j-ids.start+1,ids.stop-j)}" for j in ids)
    assert expected in diagram
assert "(A)--(b1) (b8)--(B) (C)--(D) (E)--(A) (x8)--(D)" in diagram
assert "(B)--(C) (E)--(x2)" in diagram
for pairs,style,row in [("1/2,3/4,5/6,7/8","old","b"),("2/3,4/5,6/7","off","b"),
                        ("2/3,4/5,6/7","off","x"),("3/4,5/6,7/8","old","x")]:
    draw = diagram.split("{"+pairs+"}")[1].split(";")[0]
    assert r"\draw["+style+"]" in draw
    assert "("+row+r"\i)--("+row+r"\j)" in draw


# Read Table 2, including the subscripts in the names of the local sites.
table = paper.split(r'\label{fixed}')[1].split(r'\bottomrule')[0]
paths = defaultdict(list)
for row in table.splitlines():
    fields = row.split("&")
    if len(fields)!=5 or not fields[2].startswith("$"):
        continue
    s,r,word,bits,levels = fields
    if s:
        stage = int(s)
        assert int(r)==2*stage+2+stage//2
    distances = levels.split("$")[1].split(",")
    values = [None if k==r"\infty" else int(k) for k in distances]
    paths[stage].append((word.strip("$").replace(" ",""),bits,values))
finite = runpy.run_path(str(home/"frozen.py"))
assert dict(paths)==finite["PATHS"]

# Verify the case prefixes and each list of vertices for the small radii.
trial_table = paper.split(r'\label{trials}')[1].split(r'\bottomrule')[0]
trials = defaultdict(list)
for n,prefix,values in re.findall(r'^(\d)&([01]+)&([\d,]+)',trial_table,re.M):
    trials[int(n)].append((prefix,tuple(map(int,values.split(",")))))
assert dict(trials)==finite["TRIALS"]
switch_table = paper.split(r'\label{closerdata}')[1].split(r'\bottomrule')[0]
switches = defaultdict(list)
for row in switch_table.splitlines():
    if not re.match(r'^\d&\d&',row):
        continue
    n,i = map(int,row.split("&")[:2])
    assert i==1+len(switches[n])
    sites = re.findall(r'\\texttt\{([^}]+)\}',row)
    switches[n].append(tuple("" if x=="-" else x for x in sites))
assert dict(switches)=={n:items for n,(_,items) in finite["SWITCH"].items()}
assert "$1,2,3,4,5,6,7,8,X,a$" in paper and "just $X,a$ from the original" in paper
print("Seed, both orders, cap, routes, colors, early cases and four drawings agree.")
