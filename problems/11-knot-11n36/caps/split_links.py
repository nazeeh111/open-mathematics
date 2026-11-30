"""Use the multivariable Alexander module to obstruct two disjoint caps."""
from collections import Counter
import json
import regina
from spherogram import Link
from level_framings import ROOT, regina_link, zero_linking_bands


def wirtinger(link):
    # Record one generator per arc from an underpass to the next. A component
    # with no underpass instead contributes one generator of its own.
    arcs=[]
    before,after,over={},{},{}
    for component, walk in enumerate(link.link_components):
        under=[i for i,s in enumerate(walk) if s.strand_index%2==0]
        if not under:
            g=len(arcs)
            arcs.append(component)
            for s in walk:
                over[s.crossing]=g
            continue
        generators=[]
        for i in under:
            generators.append(len(arcs))
            arcs.append(component)
        for j,i in enumerate(under):
            g=generators[j]
            c=walk[i].crossing
            before[c],after[c]=generators[j-1],g
            i=(i+1)%len(walk)
            while walk[i].strand_index%2:
                over[walk[i].crossing]=g
                i=(i+1)%len(walk)
    arcs.extend(range(len(link.link_components),len(link.link_components)+link.unlinked_unknot_components))
    return arcs,[(before[c],after[c],over[c],c.sign) for c in link.crossings]


def rank(mod, matrix):
    pivots={}
    for row in matrix:
        for j in range(len(row)):
            k=row[j]%mod
            if not k:
                continue
            if j in pivots:
                row=[(a-k*b)%mod for a,b in zip(row,pivots[j])]
            else:
                unit=pow(k,-1,mod)
                pivots[j]=[v*unit%mod for v in row]
                break
    return len(pivots)


def nullity(link, characters=(2,3), prime=101):
    components,relations=wirtinger(link)
    matrix=[]
    for a,b,y,sign in relations:
        if sign<0:
            a,b=b,a
        row=[0]*len(components)
        row[a]+=characters[components[y]]
        row[b]-=1
        row[y]+=1-characters[components[a]]
        assert sum(c*(characters[i]-1) for c,i in zip(row,components))%prime==0
        matrix.append(row)
    return len(components)-1-rank(prime,matrix)


def main():
    # Hopf has Alexander rank zero; the actual two-component unlink has rank one.
    assert nullity(Link('L2a1'))==0
    unlink=Link([])
    unlink.unlinked_unknot_components=2
    assert nullity(unlink)==1
    source=regina_link(Link(json.loads((ROOT/'census/19nh_000055346.json').read_text())))
    seen=set()
    def visit(sig,l):
        key=l.sig()
        if key in seen:
            return False
        seen.add(key)
        diagram=Link([tuple(v-1 for v in row) for row in regina.Link.fromSig(key).pdData()])
        counts=Counter()
        for coords,under,twist,candidate in zero_linking_bands(diagram,1):
            counts['tested']+=1
            if nullity(candidate)==0 or nullity(candidate,(5,7),103)==0:
                counts['obstructed']+=1
                continue
            counts['pass']+=1
            simple=candidate.copy()
            simple.simplify('basic')
            if simple.unlinked_unknot_components:
                counts['separate_unknot']+=1
                if simple.crossings and regina_link(simple).sig()==key:
                    counts['original_knot_and_unknot']+=1
                    continue
            print(json.dumps(dict(key=key,coords=coords,under=under,twist=twist,
                                  pd=candidate.PD_code())),flush=True)
        print(json.dumps(dict(key=key,counts=counts)),flush=True)
        return False
    assert not source.rewrite(0,1,visit)


if __name__=='__main__':
    main()
