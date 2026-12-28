"""Independent graph check for the obstruction to a single path.

Only the seed and the table of disk routes are imported. Instead of splicing
cyclic lists, this program updates side marks and checks their connectivity.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import re
import runpy

if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")

HERE = Path(__file__).resolve().parent
SEED = json.loads((HERE/"overlap.json").read_text())
TABLE = runpy.run_path(str(HERE/"replay.py"))["ROUTES"]
CORE = set("abc Xab XYb Ybw XYZ".split())
HOLES = {"abc","XYZ"}
SIDES = ("ac","bc","bw","YZ","XZ","Xa","Yw")


def key(xs):
    return "".join(sorted(xs))


def crossings(order,close):
    pairs = zip(order,order[1:]+order[:int(close)])
    return {key(set(a)&set(b)) for a,b in pairs}


def dual(faces):
    adj = {t:set() for t in faces}
    owners = defaultdict(list)
    for t in faces:
        for e in combinations(t,2):
            owners[key(e)].append(t)
    for e,F in owners.items():
        assert len(F)==2
        a,b = F
        adj[a].add(b)
        adj[b].add(a)
    return adj,owners


def distances(graph,starts):
    d = dict.fromkeys(starts,0)
    todo = deque(d)
    while todo:
        x = todo.popleft()
        for y in graph[x]:
            if y not in d:
                d[y] = d[x]+1
                todo.append(y)
    return d


def check_cycle(faces,owners,marks,missing):
    graph = {t:set() for t in faces-missing}
    for e in marks:
        a,b = owners[e]
        graph[a].add(b)
        graph[b].add(a)
    assert all(len(ns)==2 for ns in graph.values())
    assert set(distances(graph,["tuw"]))==set(graph)
    assert marks & {"tu","tw","uw"}=={"tu","tw"}


def insert(faces,cycles,frame,ids):
    u,v,a,b = frame
    old = {key(u+v+a),key(u+v+b)}
    assert old <= faces and not old & (CORE|{"tuw"})
    rename = dict(zip("15u0",frame))
    rename.update({x:next(ids) for x in "2346789ABv"})
    sides = list(map(key,(u+a,a+v,v+b,b+u)))
    disk = None
    for marks in cycles:
        ports = {str(i) for i,e in enumerate(sides) if e in marks}
        assert len(ports)==(2 if key(u+v) in marks else 4)
        routes, = [paths for _,paths in TABLE.values()
                   if set("".join(p for p,_ in paths))==ports]
        marks.discard(key(u+v))
        new = set()
        for _,words in routes:
            order = [key(rename[x] for x in t) for t in words.split()]
            new.update(order)
            marks.update(crossings(order,False))
        assert len(new)==22 and (disk is None or new==disk)
        disk = new
    faces.difference_update(old)
    faces.update(disk)
    return rename


# Symbolic paths, vertex colors and the larger incident distance at each
# edge. None denotes an opening edge. The two blocks form Table 2.
PATHS = {
    3: [
        ("tZ34a","00111",[12,11,11,10]),
        ("4z","11",[10]),
        ("tuDY","0100",[None,12,10]),
    ],
    5: [
        ("tZcq_2h_Ah_v","001011",[18,18,17,16,15]),
        ("q_8q_2h_B","000",[16,15]),
        ("cq_4q_9","100",[19,19]),
        ("ch_3h_8","110",[15,15]),
        ("tujni","01111",[None,18,16,15]),
        ("tw","01",[None]),
        ("Z34ga","01101",[17,15,15,15]),
    ]
}


def check_obstruction(i,stage,dist,owners,short,root,first):
    radius = 2*i+2+stage//2
    fixed = defaultdict(set)
    for e,F in owners.items():
        if any(t=="tuw" or dist[t]>radius for t in F):
            x,y = e
            fixed[x].add(y)
            fixed[y].add(x)
    color = {"t":0}
    todo = deque(color)
    while todo:
        x = todo.popleft()
        for y in fixed[x]:
            bit = color[x] ^ int(key(x+y) in short)
            if y not in color:
                todo.append(y)
                color[y] = bit
            assert color[y]==bit

    if i==stage==5:
        assert [sum(x==j for x in dist.values()) for j in range(15,20)]==[42,40,16,13,3]
        assert sum(map(len,fixed.values()))==2*204 and len(fixed)==len(color)==90
        assert Counter(color.values())=={0:47,1:43}
    h = first["bc"]
    z = first["XZ"]["6"]
    g = first["Xa"]["4"]
    for word,bits,levels in PATHS[stage]:
        path = re.sub(r'([qh])_(.)',lambda m: (root if m[1]=="q" else h)[m[2]],word)
        path = path.replace("z",z).replace("g",g)
        assert "".join(str(color[x]) for x in path)==bits
        assert len(path)==len(levels)+1
        for x,y,level in zip(path,path[1:],levels):
            e = key(x+y)
            assert x in fixed[y]
            if level is None:
                assert "tuw" in owners[e]
            elif i==stage:
                assert max(dist[f] for f in owners[e])==level

    # Every primal cycle must use an edge of a Hamiltonian dual cycle.
    if stage<5:
        witness = ["XYZ","Xa4"+z]
        missing = ["X"]
    else:
        witness = [
            "abc","Yinjuw",
            "bYZt"+root["4"]+root["9"]+root["8"]+root["2"]+h["B"]+h["6"],
            "c"+h["3"]+h["2"],h["6"]+h["7"]+h["v"],h["2"]+h["7"]+h["8"],
        ]
        missing = ["b","Y",h["2"],h["6"],h["7"]]
    for cycle in witness:
        assert len(set(cycle))==len(cycle)
        assert all(key(x+y) in owners for x,y in zip(cycle,cycle[1:]+cycle[:1]))
    for bits in product(range(2),repeat=len(missing)):
        trial = color | dict(zip(missing,bits))
        assert any(len({trial[x] for x in cycle})==1 for cycle in witness)
    return radius


# For the first two rounds, these prefixes cover every assignment to
# the specified sites of the most recent disk at XZ. The tuples count
# simultaneous waves of forced vertex colors before a contradiction.
TRIALS = {
    1: [("0",(10,)),("1",(9,4))],
    2: [
        ("1",(11,8,7,9,3,3)),
        ("01",(11,6,7,9,3,2,2)),
        ("000",(13,7,7,9)),
        ("0010",(14,6,6,9)),
        ("00110",(12,7,8)),
        ("00111",(11,6,7,8,4)),
    ],
}


def trial(graph,initial):
    """Return the batch sizes and the terminal obstruction."""
    color = dict(initial)
    sizes = []
    while True:
        # Components induced by already assigned vertices of one color.
        mono = {x:{y for y in graph[x] if color.get(y)==c} for x,c in color.items()}
        root = {}
        for x in mono:
            if x in root:
                continue
            component = distances(mono,[x])
            if sum(len(mono[y]) for y in component)>=2*len(component):
                return tuple(sizes),"cycle"
            root.update(dict.fromkeys(component,x))
        batch = {}
        for x in graph.keys()-color.keys():
            counts = Counter(root[y] for y in graph[x] if y in root)
            blocked = {color[y] for y,n in counts.items() if n>=2}
            if len(blocked)==2:
                return tuple(sizes),x
            if blocked:
                batch[x] = 1-blocked.pop()
        assert batch, "the displayed sequence of forced colors stopped early"
        sizes.append(len(batch))
        color.update(batch)


def short_exclusion(i,owners,dist,short,disks):
    radius = 2*i+3
    graph = defaultdict(set)
    fixed = defaultdict(set)
    for e,triangles in owners.items():
        a,b = e
        graph[a].add(b)
        graph[b].add(a)
        if any(f=="tuw" or dist[f]>radius for f in triangles):
            fixed[a].add(b)
            fixed[b].add(a)
    base = {"t":0}
    queue = deque(base)
    while queue:
        x = queue.popleft()
        for y in fixed[x]:
            c = base[x]^int(key(x+y) in short)
            if y not in base:
                base[y] = c
                queue.append(y)
            assert base[y]==c
    assert len(base)==len(fixed)==(70 if i==1 else 84)
    patch = disks[i,"XZ"]
    order = "2" if i==1 else "7A246"
    variables = [patch[x] for x in order]
    assert set(variables).isdisjoint(base)
    for bits in product("01",repeat=len(order)):
        assert sum("".join(bits).startswith(p) for p,_ in TRIALS[i])==1
    for prefix,expected in TRIALS[i]:
        inputs = base | dict(zip(variables,map(int,prefix)))
        sizes,reason = trial(graph,inputs)
        assert sizes==expected
        assert reason==(patch["8"] if i==1 and prefix=="0" else "cycle")
    return radius


# Switch all edges with just one endpoint among the named vertices.
# Each row gives the three local lists at ac, XZ and Xa, in this order.
SWITCH = {
    1: ("12345678Xa", [("v38AB","v38AB","234789A")]),
    2: ("Xa", [
        ("368","368","23467"),
        ("v389B","v389B","v2346789AB"),
    ]),
    3: ("Xa", [
        ("368","67","267"),
        ("v389B","v2369B","238A"),
        ("v8B","","v379B"),
    ]),
    4: ("Xa", [
        ("267","67","267"),
        ("v3689","v2369B","v2346789AB"),
        ("v8B","","248A"),
        ("v8B","v69","v379B"),
    ]),
}


def closer_cycle(i,faces,owners,dist,short,disks):
    base,entries = SWITCH[i]
    assert len(entries)==i
    sites = set(base)
    for j,groups in enumerate(entries,1):
        for side,local in zip(("ac","XZ","Xa"),groups):
            assert set(local)<=set("v2346789AB")
            sites.update(disks[j,side][x] for x in local)
    delta = {e for e in owners if len(sites.intersection(e))==1}
    check_cycle(faces,owners,short^delta,set())
    changed = {f for e in delta for f in owners[e]}
    assert "tuw" not in changed and HOLES<=changed
    assert len(changed-HOLES)==[52,76,124,146][i-1]
    assert max(dist[f] for f in changed)==2*i+4
    return 2*i+4


def case(rounds=5):
    assert rounds >= 5 and 10*(1+7*rounds)<=0xd800-0x1000
    order = SEED["full"]
    faces = set(order)
    short = crossings(SEED["cycle"],True)
    full = crossings(order,True)
    ids = (chr(x) for x in range(0x1000,0xd800))
    root = insert(faces,[short,full],"btcw",ids)
    first = {}
    disks = {}
    previous = {}
    for i in range(1,rounds+1):
        for e in SIDES:
            _,owners = dual(faces)
            f, = set(owners[e])-CORE
            u,a = e
            v, = set(f)-set(e)
            g, = set(owners[key(u+v)])-{f}
            b, = set(g)-set(f)
            patch = insert(faces,[short,full],u+v+a+b,ids)
            disks[i,e] = patch
            if i==1:
                first[e] = patch
        graph,owners = dual(faces)
        check_cycle(faces,owners,short,HOLES)
        check_cycle(faces,owners,full,set())
        disk = {f:ns-{"tuw"} for f,ns in graph.items() if f!="tuw"}
        dist = distances(disk,CORE)
        assert len(dist)==len(faces)-1==83+140*i
        for t,d in previous.items():
            assert dist[t]>=d+2
        previous = {t:d for t,d in dist.items() if d>2}
        L = 2*i+2
        differing = full^short
        changed = [f for f in dist if f not in HOLES and
                   any(key(e) in differing for e in combinations(f,2))]
        top = max(dist[f] for f in changed)
        assert len(changed)==32*i-6 and top<=L+3
        if i<=2:
            radius = short_exclusion(i,owners,dist,short,disks)
        for stage in PATHS:
            if stage<=i:
                radius = check_obstruction(i,stage,dist,owners,short,root,first)
        if i<=4:
            top = closer_cycle(i,faces,owners,dist,short,disks)
        assert radius+1==top
        print(f"Round {i}. No traversal through radius {radius}. "
              f"Verified a traversal at radius {top}.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds",type=int,default=5,help="Check at least five rounds. Default 5.")
    args = parser.parse_args()
    if args.rounds<5 or 10*(1+7*args.rounds)>0xd800-0x1000:
        parser.error("Need at least five rounds and enough labels in the finite pool.")
    case(args.rounds)
