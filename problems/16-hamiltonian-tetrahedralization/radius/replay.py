#!/usr/bin/env python3
"""Exact replay of the finite certificates and optional radius construction.

No third-party packages. This verifies the finite ingredients and runs the
construction for a requested radius. The universal argument is in the paper.
"""
import argparse
from collections import Counter, defaultdict, deque
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")


def key(word):
    return "".join(sorted(word))


def subs(word, n=2):
    return (key(q) for q in combinations(word, n))


def area(v, word):
    (x, y, z, _), (a, b, c, _), (d, e, f, _) = (v[i] for i in word)
    return x*(b*f-c*e) - y*(a*f-c*d) + z*(a*e-b*d)


def det(v, word):
    return sum((-1)**(3-i)*v[x][3]*area(v, word[:i]+word[i+1:])
               for i, x in enumerate(word))


def form(v, tri):
    """Linear form det(first three rows, variable last row)."""
    (x,y,z,h), (a,b,c,m), (d,e,f,u) = (v[i] for i in tri)
    return (-(y*(c*u-m*f)-z*(b*u-m*e)+h*(b*f-c*e)),
            x*(c*u-m*f)-z*(a*u-m*d)+h*(a*f-c*d),
            -(x*(b*u-m*e)-y*(a*u-m*d)+h*(a*e-b*d)),
            x*(b*f-c*e)-y*(a*f-c*d)+z*(a*e-b*d))


def sign_forms(v, faces, sites=None):
    sites = set(v if sites is None else sites)
    for tri in faces:
        a,b,c,d = form(v,tri)
        sign = 0
        for x in sites-set(tri):
            i,j,k,h = v[x]
            t = a*i+b*j+c*k+d*h
            if not t or sign*t < 0:
                return False
            if not sign:
                sign = 1 if t > 0 else -1
    return True


def proper(v, ab, cd):
    a,b = ab
    c,d = cd
    return (area(v,ab+c)*area(v,ab+d) < 0 and
            area(v,cd+a)*area(v,cd+b) < 0)


def separated(v, ab, cd):
    """An open condition sufficient for nonintersection."""
    a,b = ab
    c,d = cd
    return (area(v,ab+c)*area(v,ab+d) > 0 or
            area(v,cd+a)*area(v,cd+b) > 0)


def inside(v, x, t):
    return all(area(v,t)*area(v,side+x) > 0 for side in
               (t[:2], t[1:], t[2]+t[0]))


def dual(faces):
    incident = defaultdict(list)
    for f in faces:
        for e in subs(f):
            incident[e].append(f)
    assert all(len(a) <= 2 for a in incident.values())
    adjacency = {f:[] for f in faces}
    for pair in incident.values():
        if len(pair) == 2:
            a,b = pair
            adjacency[a].append(b)
            adjacency[b].append(a)
    return adjacency, incident


def sphere(faces):
    sites = set("".join(faces))
    assert len(faces) == 2*len(sites)-4
    assert all(f == key(f) and len(set(f)) == 3 for f in faces)
    _, inc = dual(faces)
    assert all(len(pair)==2 for pair in inc.values())
    graph = defaultdict(set)
    for a,b in inc:
        graph[a].add(b)
        graph[b].add(a)
    assert min(map(len,graph.values())) >= 5
    for x, nbrs in graph.items():
        for a,b in combinations(nbrs,2):
            if b in graph[a]:
                assert key(x+a+b) in faces
    return graph


def joins(order, ends=None):
    assert len(set(order)) == len(order)
    if ends:
        assert set(ends[0]) <= set(order[0]) and set(ends[1]) <= set(order[-1])
    else:
        order = order+[order[0]]
    for a,b in zip(order,order[1:]):
        assert len(set(a)&set(b)) == 2, (a,b)


def hull(v, faces):
    assert set("".join(faces)) == set(v)-{"p"}
    if not all(h+k > 0 and (x=="p" or k>0)
               for x, (_,_,k,h) in v.items()):
        return False
    return (sign_forms(v,faces-{"tuw"}|{"ptu","ptw","puw"}) and
            sign_forms(v,["tuw"],set(v)-{"p"}) and
            det(v,"tuwp")*det(v,"tuwa") < 0)


def patch_boundary(v, cells):
    boundary = Counter()
    occupied = set()
    for t in cells:
        assert det(v,t)
        for i,x in enumerate(t):
            f = key(t[:i]+t[i+1:])
            sign = 1 if det(v,f+x)>0 else -1
            assert (f,sign) not in occupied
            occupied.add((f,sign))
            boundary[f] += sign
    return {f:n for f,n in boundary.items() if n}


def passage(v, old, new, entry, exit_face, flips):
    """Check each strict piercing in order, then its traversal and boundary."""
    active = {key(t) for t in old}
    for uv,ij in flips:
        u,w = uv
        i,j = ij
        assert proper(v,uv,ij)
        assert det(v,"p"+uv+i)*det(v,"p"+uv+j) < 0
        coeff = [det(v,ij+side) for side in ("p"+u,uv,w+"p")]
        assert min(coeff)>0 or max(coeff)<0
        removed = {key("p"+uv+i),key("p"+uv+j)}
        added = {key("p"+u+ij),key("p"+w+ij),key(uv+ij)}
        assert removed <= active and not (added & active)
        assert patch_boundary(v,removed)==patch_boundary(v,added)
        active = active-removed | added
    assert active == {key(t) for t in new} and len(active)==len(new)
    assert set(entry) <= set(new[0])
    assert set(exit_face) <= set(new[-1])
    for a,b in zip(new,new[1:]):
        assert len(set(a)&set(b)) == 3
    assert patch_boundary(v,old) == patch_boundary(v,new)


CORE = set("abc Xab XYb Ybw XYZ".split())
OMISSIONS = {"abc","XYZ"}
TIPS = {"ac":"5", "bc":"t", "bw":"t", "YZ":"d", "XZ":"3", "Xa":"4", "Yw":"k"}
RIM = set("tuw")
CORE_VERTICES = set("abcXYZw")
SOURCE = set("pabcXYZw")


def check_local(v, *, seed=False):
    assert all(area(v,t)>0 for t in ("abc","baX","bXY","bYw","YXZ"))
    for word in ("aYbX","cYab","XwbY","ZwXY"):
        assert proper(v,word[:2],word[2:])
    assert inside(v,"a","bcX") and inside(v,"X","YZb")
    assert separated(v,"cw","ab")
    passage(v,["pabc","pbaX","pbXY"],
            ["pXaY","bXaY","abcY","pacY","pbcY"],"paX","pbY",
            [("bX","aY"),("ab","cY")])
    passage(v,["pbXY","pbYw","pYXZ"],
            ["pbXw","YbXw","XYZw","pXZw","pYZw"],"pbX","pYw",
            [("bY","Xw"),("XY","Zw")])
    if not seed:
        return
    assert [area(v,t) for t in ("cwa","cwb")] == [-4270,-3020]
    pos = {x:v[x] for x in SOURCE}
    pos["w"] = (7,-20,10,15)
    assert sign_forms(pos,CORE)
    assert all(det(pos,t) for t in subs(pos,4))
    assert inside(pos,"a","bcX") and inside(pos,"X","YZb")
    assert all(proper(pos,e[:2],e[2:]) for e in
               ("aYbX","cYab","XwbY","ZwXY","awbX","cwab"))
    passage(pos,["p"+f for f in CORE],
            "Xapw acpw bcpw abcw Xabw XYbw XYZw XZpw YZpw".split(),"paX","pYw",
            [("bY","Xw"),("bX","aw"),("ab","cw"),("XY","Zw")])


def guard_geometry(v, label):
    pool = CORE_VERTICES | set(label)
    possible = defaultdict(set)
    for x,e in label.items():
        for y in pool:
            if y in e or label.get(y) == e:
                continue
            if not separated(v,e,x+y):
                possible[e].add(label.get(y,y))
    for e in TIPS:
        allowed = {"Yw"} if e == "XZ" else set("bYw") if e=="Xa" else set()
        assert possible[e] <= allowed, (e,possible[e])
    return dict(possible)


def check_seed(v, full, short):
    assert len(v) == 35 and len(full) == 64
    assert [area(v,t) for t in ("abc","baX","bXY","bYw","YXZ")] == [800,1000,1000,6900,500]
    assert v["p"] == [0,0,0,1]
    assert all(det(v,t)!=0 for t in subs(v,4))
    for f in subs(v,3):
        i = next(q for q in v if q not in f)
        assert det(v,f+i) == sum(a*b for a,b in zip(form(v,f),v[i]))
    check_local(v, seed=True)
    assert short[short.index("Xab")-1:short.index("Xab")+4] == [
        "4Xa","Xab","XYb","Ybw","Ykw"]
    # Two boundary sides have the same old tip. Give it an alias so the
    # open separation tests are performed for both occurrences.
    v2 = dict(v)
    lab = {}
    for i,(e,q) in enumerate(TIPS.items()):
        s = chr(0x400+i)
        v2[s] = v[q]
        lab[s] = e
    for s,e in lab.items():
        assert key(e+TIPS[e]) in full
    hit = guard_geometry(v2,lab)
    assert hit["XZ"] == {"Yw"} and hit["Xa"] == set("bYw")
    print("Seed: 35 vertices in general position. Both two-flip repairs and the joint criterion pass.")


def cap_data():
    s = {"u":(0,0,2,1),"v":(0,0,-2,1)}
    top = [(2,0),(1,2),(-1,2),(-2,0),(-1,-2),(1,-2)]
    bottom = [(2,1),(0,2),(-2,1),(-2,-1),(0,-2),(2,-1)]
    s.update({x:(a,b,1,1) for x,(a,b) in zip("012345",top)})
    s.update({x:(a,b,-1,1) for x,(a,b) in zip("6789AB",bottom)})
    return s


FRAME = "15u0"
PORTS = ["1u","u5","50","01"]
ROUTES = {
  "1001": [
    "10248Av",
    [
      [
        "02",
        "12u 23u 238 389 89v 9Av 49A 349 34u 45u 45A 5AB ABv 6Bv 67v 78v 278 127 167 016 06B 05B"
      ]
    ]
  ],
  "1010": [
    "1u789AB",
    [
      [
        "13",
        "45u 34u 23u 12u 127 278 238 389 349 49A 45A 5AB 05B 06B 6Bv ABv 9Av 89v 78v 67v 167 016"
      ]
    ]
  ],
  "1011": [
    "1u037Av",
    [
      [
        "12",
        "45u 34u 349 389 238 23u 12u 127 278 78v 89v 9Av 49A 45A 5AB ABv 6Bv 67v 167 016 06B 05B"
      ]
    ]
  ],
  "1100": [
    "152346v",
    [
      [
        "01",
        "12u 23u 34u 45u"
      ],
      [
        "23",
        "05B 5AB 45A 49A 349 389 238 278 127 167 67v 78v 89v 9Av ABv 6Bv 06B 016"
      ]
    ]
  ],
  "0111": [
    "5u0379v",
    [
      [
        "03",
        "12u 23u 238 389 89v 78v 278 127 167 67v 6Bv ABv 9Av 49A 349 34u 45u 45A 5AB 05B 06B 016"
      ]
    ]
  ]
}


def check_cap():
    h = cap_data()
    all_faces = None
    for pattern, (black,paths) in ROUTES.items():
        assert "".join(str(int(x in black)) for x in FRAME) == pattern
        covered = []
        for ij,route in paths:
            i,j = map(int,ij)
            t = route.split()
            joins(t, [PORTS[i],PORTS[j]])
            covered += t
            sides = [PORTS[i],PORTS[j]]+[key(set(f)&set(g)) for f,g in zip(t,t[1:])]
            assert all(len(set(black)&set(edge)) == 1 for edge in sides)
        assert len(set(covered)) == len(covered) == 22
        if all_faces is not None:
            assert set(covered) == all_faces
        all_faces = set(covered)
    closed = all_faces|{"01u","05u"}
    graph = sphere(closed)
    assert sign_forms(h,closed)
    assert all(len(graph[q]) >= 5 for q in FRAME)
    adj,inc = dual(all_faces)
    owners = [inc[key(e)][0] for e in PORTS]
    assert len(set(owners)) == 4
    for i,o in enumerate(owners):
        opposite = "0" if i<2 else "u"
        assert all(opposite not in t for t in [o]+adj[o])
        assert not (set(owners)&set(adj[o]))
        assert len(set(o)&set(FRAME)) == 2
    assert not (set(owners[0])&set(owners[3])-set(FRAME))
    assert not (set(owners[1])&set(owners[2])-set(FRAME))
    # Distances from port 0, including all sites at the opposite corner.
    dists = bfs(adj,[owners[0]])
    assert [dists[t] for t in owners] == [0,3,5,3]
    assert [dists[t] for t in ("016","06B","05B")] == [3,4,5]
    assert {t for t in all_faces if "0" in t} == {"016","06B","05B"}
    assert {t for t in all_faces if dists[t]<=2} == {"12u","127","23u","167","278","238","34u"}
    d = det(h,FRAME)
    assert d == 4
    coeff = {x:[det(h,FRAME.replace(q,x))*(1 if d>0 else -1) for q in FRAME]
             for x in h if x not in FRAME}
    assert all(a>0 and b>0 for a,b,c,k in coeff.values())
    print("Cap: 24 supports, all five routings, distances and frame signs pass.")
    return coeff


def splice(cycle, frame, rename):
    u,v,p,q = frame
    ports = [key(u+p),key(p+v),key(v+q),key(q+u)]
    a,b = sorted([cycle.index(key(u+v+p)),cycle.index(key(u+v+q))])
    assert a>0
    slices = [(a,b+1)] if b==a+1 else [(a,a+1),(b,b+1)]
    sought = {}
    for lo,hi in slices:
        entering = ports.index(key(set(cycle[lo-1])&set(cycle[lo])))
        leaving = ports.index(key(set(cycle[hi-1])&set(cycle[hi%len(cycle)])))
        sought[key(str(entering)+str(leaving))] = (lo,hi,entering)
    for pattern,(_,paths) in ROUTES.items():
        if set(t[0] for t in paths) == set(sought):
            break
    else:
        raise AssertionError(sought)
    replacements = []
    for pair,route in paths:
        lo,hi,entering = sought[pair]
        new = [key(rename[x] for x in f) for f in route.split()]
        if int(pair[0]) != entering:
            new.reverse()
        replacements.append((lo,hi,new))
    out = cycle.copy()
    for lo,hi,new in sorted(replacements,reverse=True):
        out[lo:hi] = new
    joins(out)
    return out,pattern


def verify_instance(v, full, short, black):
    assert full[0] == short[0] == "tuw"
    for path in (full,short):
        assert set(path[1])&RIM == {"t","w"} and set(path[-1])&RIM == {"t","u"}
    # The two particular neighbors of the opening may be subdivided
    # farther out. Only their sides at the opening are prescribed.
    joins(full)
    joins(short)
    for f,g in zip(short,short[1:]+short[:1]):
        assert len(set(f)&set(g)&black)==1
    assert set(short) == set(full)-OMISSIONS
    j = short.index("Xab")
    assert short[j:j+3] == ["Xab","XYb","Ybw"]
    assert set(short[j-1]) & set(short[j]) == set("Xa")
    assert set(short[j+2]) & set(short[j+3]) == set("Yw")
    assert not set("abcXYZ") & set("tuw")
    adj,_ = dual(set(full)-{"tuw"})
    assert bfs(adj,["abc"])["XYZ"] == 3
    assert all(len(set(f)&black) in (1,2) for f in short)
    assert set("abc") <= black and not (set("XYZ")&black)
    graph = sphere(set(full))
    assert min(len(graph[x]) for x in CORE_VERTICES-{"w"}) >= 6
    assert hull(v,set(full))
    _,inc = dual(full)
    for f in OMISSIONS:
        for e in subs(f):
            tips = "".join(key(set(t)-set(e)) for t in inc[e])
            assert separated(v,e,tips)
    print(f"Verified {len(v)} vertices, {len(full)} completed faces and both orders.")


def bfs(adj, starts):
    dist = dict.fromkeys(starts,0)
    todo = deque(dist)
    while todo:
        f = todo.popleft()
        for g in adj[f]:
            if g not in dist:
                dist[g] = dist[f]+1
                todo.append(g)
    return dist


def first_outside(full, labels, *, targets=False):
    """Minimum step from the core to a face using a forbidden site, by side."""
    adj,inc = dual(full)
    distances = {}
    for e in TIPS:
        start, = [f for f in inc[e] if f not in CORE]
        assert all(x in e or labels.get(x)==e for x in start)
        todo = deque([(start,1)])
        wrong = set()
        best = len(full)+1
        seen = {start} | CORE
        while todo:
            f,d = todo.popleft()
            if d>best:
                break
            if any(x not in e and labels.get(x)!=e for x in f):
                best = d
                wrong.add(f)
                continue
            for g in adj[f]:
                if g not in seen:
                    seen.add(g)
                    todo.append((g,d+1))
        assert wrong
        distances[e] = wrong if targets else best
    assert set(distances)==set(TIPS)
    return distances


def layers(full, short, labels, bound):
    """Check the disk ball, then compare the two exhibited traversals by layer."""
    adj,inc = dual(set(full)-{"tuw"})
    dist = bfs(adj,CORE)
    assert set(dist) == set(full)-{"tuw"}
    assert max(dist.values()) >= bound
    by_side = {}
    for f,d in dist.items():
        if 0 < d < bound:
            choices = [e for e in TIPS if all(x in e or labels.get(x)==e for x in f)]
            e, = choices
            by_side[f] = e
            for g in adj[f]:
                if g in CORE:
                    assert key(set(g)&set(f)) == e
    for f,e in by_side.items():
        assert all(by_side.get(g,e)==e for g in adj[f])

    def faces(order):
        steps = {}
        for i,f in enumerate(order):
            left = key(set(f)&set(order[i-1]))
            right = key(set(f)&set(order[(i+1)%len(order)]))
            steps[f] = {left,right}
        return steps

    old, new = faces(short), faces(full)
    changed = {f for f in old if old[f]!=new[f]}
    assert "tuw" not in changed
    counts = Counter(dist[f] for f in changed)
    assert all(counts[j]>=2 for j in range(1,bound))
    assert counts[bound]>=1
    rounds = (bound-2)//2
    assert len(changed)==32*rounds-6
    assert max(counts)<=bound+3

    # Independent comparison of the two cycles in the cubic sphere dual.
    def edges(order):
        return {tuple(sorted((f,g))) for f,g in zip(order,order[1:]+order[:1])}

    delta = defaultdict(set)
    for f,g in edges(full)^edges(short):
        delta[f].add(g)
        delta[g].add(f)
    assert set(delta)==changed|OMISSIONS
    assert all(len(nbrs)==2 for nbrs in delta.values())
    affected = set(bfs(delta,OMISSIONS))
    assert max(dist[f] for f in affected) >= bound
    assert len(affected & changed)>=2*bound-1
    print(f"Displayed orders differ at {len(changed)} old visits, "
          f"the farthest at distance {max(counts)}.")


def exact_radius(full, short, labels, bound, disks):
    """Check the first forbidden faces, the parity cut and the explicit switch."""
    def face(e,local,turn=1):
        return key(disks[turn,e][i] for i in local)

    terminals = first_outside(full,labels,targets=True)
    for e in TIPS:
        assert terminals[e]=={face("Xa" if e=="XZ" else e,"016")}

    disk = set(full)-{"tuw"}
    adj,inc = dual(disk)
    dist = bfs(adj,CORE)
    ball = {f for f in disk if dist[f]<=bound}
    outside,_ = dual(ball-CORE)
    tip = {e:next(f for f in inc[e] if f not in CORE) for e in TIPS}
    groups = {frozenset({"ac"}),frozenset({"bc","bw"}),frozenset({"YZ"}),
              frozenset({"XZ","Xa"}),frozenset({"Yw"})}
    by_reachability = set()
    for root in tip.values():
        component = set(bfs(outside,[root]))
        by_reachability.add(frozenset(e for e,f in tip.items() if f in component))
    assert by_reachability == groups

    def marks(cycle):
        return {key(set(a)&set(b)) for a,b in zip(cycle,cycle[1:]+cycle[:1])}

    used = marks(short)
    assert used & TIPS.keys()=={"Xa","Yw"}
    # At the first disk at Xa, the neighbors across ports 1 and 2 are
    # beyond the ball. The short order uses ports 0 and 3 only.
    port = [face("Xa",e) for e in PORTS]
    assert [i for i,e in enumerate(port) if e in used]==[0,3]
    for i,x in [(1,"24a"),(2,face("XZ","06B"))]:
        assert x in inc[port[i]] and x not in ball

    # A side with exactly one end in {b,X} is switched.
    switch = {e for e in inc if len(set(e)&set("bX"))==1}
    revised = used ^ switch
    assert all(len(set(subs(f))&revised)==2 for f in full)
    assert not (set(subs("tuw"))&switch)
    changed = {f for f in disk if set(subs(f))&switch}
    assert changed <= ball and max(dist[f] for f in changed)==bound
    assert len(changed-OMISSIONS)==4*bound+2

    # Trace both exterior arcs between their prescribed first and last sides.
    for first,last,length in [("bc","bw",2*bound),("XZ","Xa",2*bound-1)]:
        previous, = [f for f in inc[first] if f in CORE]
        e = first
        for j in range(length):
            assert (e in used)==bool(j%2)
            f, = [x for x in inc[e] if x!=previous]
            assert f not in CORE
            previous = f
            e, = (set(subs(f))&switch)-{e}
        assert e==last and (e in used)==bool(length%2)
    print(f"The selection at radius {bound} changes {4*bound+2} old visits. "
          "The two exterior arcs and the boundary contacts pass.")


def prime_above(n):
    q = n+1
    while any(q%i==0 for i in range(2,isqrt(q)+1)):
        q += 1
    return q


def perturb(v, labels, full):
    """Force general position by a Vandermonde determinant modulo a prime."""
    prime = prime_above(len(v))
    # The apex has parameter zero. No two parameters agree modulo prime.
    index = {"p":0}
    index.update({x:t for t,x in enumerate(sorted(set(v)-{"p"}),1)})
    scale = prime
    _,inc = dual(full)
    while True:
        out = {}
        for x,t in index.items():
            i,j,k,h = v[x]
            out[x] = [scale*i+t, scale*j+t*t, scale*k+t**3, scale*h+1-t**3]
        # For t=0 this row can be replaced by the unscaled apex.
        out["p"] = [0,0,0,1]
        if hull(out,set(full)) and all(
                separated(out,e,"".join(key(set(t)-set(e)) for t in inc[e]))
                for f in OMISSIONS for e in subs(f)):
            try:
                check_local(out)
                guard_geometry(out,labels)
            except AssertionError:
                pass
            else:
                break
        scale *= 100
    assert set(index.values()) == set(range(len(v)))
    for x,(i,j,k,h) in out.items():
        t = index[x]
        assert (i%prime,j%prime,k%prime,(k+h)%prime)==(t,t**2%prime,t**3%prime,1)
    print(f"All quadruples certified in general position modulo {prime}.")
    return out


def construct(radius):
    """Return integer rows, two cyclic orders and the side assignment."""
    if radius < 0:
        raise ValueError("radius must be nonnegative")
    data = json.loads(Path(__file__).with_name("overlap.json").read_text())
    v,full,short,black = data["g"],data["full"],data["cycle"],set(data["black"])
    check_seed(v,full,short)
    verify_instance(v,full,short,black)
    coeff = check_cap()
    if radius==0:
        return v,full,short,{}
    rounds = max(1,radius//2)
    if 10*(1+7*rounds) > 0xd800-0x1000:
        raise ValueError("Requested example exceeds the finite label pool in this replay.")
    symbols = (chr(j) for j in range(0x1000,0xd800))
    labels = {tip:e for e,tip in TIPS.items() if tip!="t"}
    count = 0
    disks = {}

    def replace(frame, tag):
        nonlocal full,short,black,count
        count += 1
        assert len(set(frame))==4
        assert key(frame[:3]) not in CORE|{"tuw"}
        assert key(frame[:2]+frame[3]) not in CORE|{"tuw"}
        rename = dict(zip(FRAME,frame))
        rename.update({x:next(symbols) for x in coeff})
        new_full,_ = splice(full,frame,rename)
        new_short,pat = splice(short,frame,rename)
        black_local = {rename[x] for x in ROUTES[pat][0]}
        if black_local&set(frame) != black&set(frame):
            black_local = set(rename.values())-black_local
        assert black_local&set(frame) == black&set(frame)
        new_sites = {rename[x] for x in coeff}
        if tag:
            disks[turn,tag] = rename
            labels.update({s:tag for s in new_sites})
        else:
            for e in ["bc","bw"]:
                [q] = [key(set(f)-set(e)) for f in new_full if set(e)<=set(f) and f not in CORE]
                assert q in new_sites and q not in labels
                labels[q] = e
        assert not set(labels)&(CORE_VERTICES|RIM)
        scale = 100
        new_faces = set(new_full)
        _,inc = dual(new_full)
        while True:
            for x,(a,b,c,d) in coeff.items():
                weights = [a*scale,b*scale*scale,c,d]
                v[rename[x]] = [sum(z*v[p][j] for p,z in zip(frame,weights)) for j in range(4)]
            if hull(v,new_faces):
                try:
                    guard_geometry(v,labels)
                    for f in OMISSIONS:
                        for e in subs(f):
                            tips = "".join(key(set(t)-set(e)) for t in inc[e])
                            assert separated(v,e,tips)
                except AssertionError:
                    pass
                else:
                    break
            scale *= 100
        black.update(black_local)
        full,short = new_full,new_short
        assert len(v) == 35+10*count
        assert set(full)-set(short)==OMISSIONS
        sphere(new_faces)

    replace("btcw",None)
    distances = first_outside(full,labels)
    assert min(distances.values()) >= 2
    print(f"Separated the two tips at t. First forbidden distances {list(distances.values())}.")
    for turn in range(1,rounds+1):
        for e in TIPS:
            _,inc = dual(full)
            f, = [t for t in inc[e] if t not in CORE]
            x = key(set(f)-set(e))
            assert labels[x]==e
            u,b = e
            g, = [t for t in inc[key(u+x)] if t!=f]
            y = key(set(g)-set(f))
            replace(u+x+b+y,e)
            previous = distances
            distances = first_outside(full,labels)
            assert all(distances[z] >= previous[z]+(2 if z==e else 0) for z in TIPS)
        print(f"Round {turn} after {count} replacements. First forbidden distances "
              f"{list(distances.values())}.")
    bound = 2+2*rounds
    assert set(distances.values())=={bound} and bound>radius
    assert len(v)==45+70*rounds
    v = perturb(v,labels,full)
    verify_instance(v,full,short,black)
    layers(full,short,labels,bound)
    exact_radius(full,short,labels,bound,disks)
    print(f"Verified all seven sides through radius {bound-1} and changes in "
          f"the spanning order on layers 1 to {bound}.")
    return v,full,short,labels


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radius",type=int,default=2,
                        help="0 checks the seed and cap only. Default 2 builds one round.")
    args = parser.parse_args()
    if args.radius<0:
        parser.error("radius must be nonnegative")
    construct(args.radius)
