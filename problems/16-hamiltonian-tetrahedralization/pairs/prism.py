"""The k=3 free-end construction, including a mixed-facet realization."""
import argparse
import json

from piece import sphere, split, key, HERE
from replace import cycle_ok, crossed, rotate
from realize import drawing, path
from audit import audit_model, read


def copies(D, k):
    assert k>=3
    m = 2*k
    old = D["K"]
    r = D["root"]
    host = [(x,2+i,2+(i+1)%m) for x in (0,1) for i in range(m)]
    walk = [v for i in range(0,m,2) for v in [m+i,i,i+1,m+i+1]]
    cycle_ok(host,walk)
    K, marks = [], []
    mapping, nodes = {}, {}
    n = m+2
    for j,t in enumerate(host):
        if j<m or j%2:
            nodes[j] = len(K)
            K.append(t)
            continue
        # Side (0,4) of the local root must map to the unused rim edge.
        f = {0:t[0],4:t[2],8:t[1]}
        for i in range(max(map(max,old))+1):
            if i not in f:
                f[i] = n
                n+=1
        mapid = {}
        for i,tri in enumerate(old):
            if i!=r:
                mapid[i] = len(K)
                K.append(tuple(f[x] for x in tri))
        first = len(marks)
        marks.extend(tuple(f[x] for x in row) for row in D["marks"])
        mapping[j] = (mapid,first)
    K = sphere(K)
    T = split(K,marks)
    top = nodes[1]
    def lift(field):
        if not D[field]:
            return None
        G = T if field=="outer" else K
        seq = []
        for h in walk:
            if h in nodes:
                seq.append(nodes[h])
                continue
            local = D[field][1:]
            orig = D["T"] if field=="outer" else old
            # Enter from the preceding bottom neighbor and leave by the rung.
            if set(orig[local[0]]) & set(orig[r]) != {0,8}:
                local = local[::-1]
            assert set(orig[local[0]]) & set(orig[r]) == {0,8}
            mi,start = mapping[h]
            seq.extend(mi[v] if v < len(old) else len(K)+2*start+v-len(old) for v in local)
        cycle_ok(G,seq)
        return rotate(seq,top)
    joined = dict(K=K,T=T,marks=marks,root=top,plain=lift("plain"),
                  outer=lift("outer"),routed=lift("routed"))
    for field in ("plain","routed","outer"):
        if joined[field]:
            used = crossed(T if field=="outer" else K,joined[field])
            assert {e for e in used if set(e)<=set(K[top])}=={(0,3),(3,4)}
            if field=="routed":
                assert all(key(x,a) in used or key(x,b) in used for x,a,_,_,b in marks)
    return joined


def generate():
    for name in ["positive","negative"]:
        for k in (3,4,5):
            B = copies(read(name),k)
            if name=="negative":
                assert len(B["T"]) == 146*k and len(B["marks"])==12*k
    C = copies(read("negative"),3)
    flat = [i%2==0 for i in range(len(C["marks"]))]
    model = drawing(C,flat)
    model["direct"] = path(C,flat,False)
    audit_model(C,model,cap_edges=({0,3},{3,4}))
    assert len(model["vertices"])==222 and len(model["direct"])==437
    return json.dumps(dict(**C,models=[model]),separators=(',',':'))+'\n'


if __name__=="__main__":
    opt = argparse.ArgumentParser()
    opt.add_argument("--out",action="store_true")
    text = generate()
    file = HERE/"prism.json"
    if opt.parse_args().out:
        file.write_text(text)
    else:
        assert file.read_text()==text
        print("prism reproduced")
