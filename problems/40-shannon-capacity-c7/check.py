"""Replay the final witness, all recorded comparisons, and encoder controls."""
from itertools import combinations
from collections import Counter
from copy import deepcopy
from math import comb
from random import Random
import json
from verify import Grammar, physical_rows
from verify import (DATA, SEED, check, read, turn, mask, factor, unpack, verify,
                    physical, separated_rows, near, histogram, book_counts, combine)
from encode import Encoder
from preceding import preceding, earlier, replay, initial as initial_witness
from residual import partition


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted invalid input")


def example():
    # This is a fixed historical example. It remains testable if a later
    # book uses a different factor dictionary or orders its products anew.
    d = read(DATA / "example.json.gz")
    fs = [factor(f) for f in d["factors"]]
    rows = d["books"]["6"]
    check(len(rows) == 582 and d["row"] == 463 and d["column"] == 3,
          "source for the conditional exchange")
    book_counts(fs,rows,6)
    check(d["restrictions"] == [2,20,22,23,17], "worked example identifiers")
    cuts = [fs[i] for i in d["restrictions"]]
    u = [fs[i] for i in rows[d["row"]]]
    col = d["column"]
    original = u[:col]+u[col+1:]
    check([len(f) for f in original] == [8,19,322,8,359], "control lengths")
    check(all(set(c) <= set(f) for c,f in zip(cuts,original,strict=True)),
          "conditioning sets")
    x,y = d["drop"],d["add"]
    check((x,y) == (10219,12277) and x in u[col] and y not in u[col], "target change")
    physical(factor((set(u[col])-{x}) | {y}))
    fresh = cuts[:col]+[(y,)]+cuts[col:]
    for i,row in enumerate(rows):
        if i != d["row"]:
            check(any(not (physical(a)[0] & physical(fs[z])[1])
                      for a,z in zip(fresh,row,strict=True)), "external row conflict")
    check(list(map(histogram,cuts)) == [(0,2,6,0), (0,4,0,0), (0,206,0,0),
                                       (0,0,2,0), (0,265,21,0)], "exchange factors")
    check((mask(turn(x)),mask(turn(y))) == (3,2), "exchange parity")
    check(4*206*2*(6*265+2*21) == 2689536, "exchange gain")


def reverse_controls(doc):
    """Reversing either directed comparison would certify a false statement."""
    points=doc['factors']
    def member(tag,row,word):
        blocks=doc['books'][tag][row]
        check(all(x in {turn(y) for y in points[z]}
                  for x,z in zip(word,blocks,strict=True)), 'contact membership')
        p=1
        for x in word:
            p=combine(p,mask(x))
        return bool(p&1)
    for k,i,u,j,v in [
        ('3',3,(4892,16400,6110),87,(4892,13957,8505)),
        ('4',3,(4892,6110,12585,2400),4,(4892,8505,15287,2743))]:
        check(member(k,i,u) and not member(k+',alt',j,v),'contact roles')
        check(all(near(1<<x)>>y&1 for x,y in zip(u,v,strict=True)), 'reverse contact')


def placements(doc,report):
    check(doc['links']==[[str(i),str(i)+',alt'] for i in range(3,7)], 'links')
    reverse_controls(doc)
    sizes={}
    for t,s,h,n in report['copy_summary']:
        u=sizes.setdefault(s,[0,0,0])
        u[0]+=1
        u[1]+=h
        u[2]+=n
    check(sizes=={0:[8,33,6370],3:[4,14,4939],7:[8,19,6370],
                  2:[4,4,8722],1:[2,0,32],4:[2,0,698],8:[4,6,516],
                  6:[7,206,18409]},'terminal placement summary')
    check(sum(z[2] for z in sizes.values())==46056,'number of positions')
    check(len(doc['copies'])==39 and sum(z[1] for z in sizes.values())==282,
          'instructions')
    t,d,edits,rows=doc['copies'][12]
    check((t,d,len(edits),rows[:2])==(10,0,6,[578,579]),'copy example')
    reject(Grammar,report['side_counts'],[],None,[],[[t,d,[],[rows[0]]*2]])
    reject(Grammar,report['side_counts'],[],None,[],[[t,d,[],[22001]]])


def template_tests(enc,public,rng):
    from renewal import family,verify_family,counts
    from finite import record
    g=enc.g
    a,b=(read(DATA/name) for name in ['direct.json','templates.json'])
    verify_family(g,b)
    direct=int(a['result']['M'])
    check(g.direct_mass==direct and direct**700>g.mass**350,'direct comparison')
    q=int(b['result']['renewal']['numerator'])
    scale=10**30
    competitors=[*public.values(),*read(DATA/'truth.json')['codes'],read(DATA/'du.json'),
                 *read(DATA/'wright.json').values()]
    check(len(competitors)==18,'replay count')
    for v in [*competitors,read(DATA/'reported-kawane.json'),read(DATA/'verified.json')]:
        e,k=v['dimension'],int(v['M'])
        check(direct**e>k**350 and q**e>k*scale**e,'competitor cross powers')
    check(q**350>direct*scale**350,'explicit exponential witness')
    for obj in [a,b]:
        rec=obj['result']
        orders=Counter()
        rows=obj['instructions']['rows']
        check(rec['pairs']==comb(len(rows),2),'template comparisons')
        for r in rows:
            orders[sum(w for u,w in zip(r,(40,80,55)*2,strict=True) if u==-1)]+=1
        check(set(orders)==set(map(int,rec['renewal']['coefficients'])),'coefficient support')
        # Every change below has a specific mathematical or structural defect.
        for mode in ('repeat','universal','wrong length','same filler twice','negative'):
            bad=deepcopy(obj['instructions'])
            dest=bad['rows']
            if mode=='repeat':dest.append(dest[0])
            if mode=='universal':dest[0]=[-1]*6
            if mode=='wrong length':dest[0][0]=1
            if mode=='same filler twice':bad['filler175'].append(bad['filler175'][0])
            if mode=='negative':dest[0][0]=-2
            reject(family,g,bad)
        tampered=deepcopy(obj)
        tampered['result']['renewal']['coefficients']['0']='1'
        reject(verify_family,g,tampered)
        tampered=deepcopy(obj)
        tampered['result']['M']=str(int(rec['M'])+1)
        reject(verify_family,g,tampered)
    # Restore the checked recurrence after the negative controls.
    verify_family(g,b)
    check(len(g.rows)==len(enc.ends),'changed encoder graph')
    reject(enc.short,-1)
    reject(enc.short,g.direct_mass)
    reject(counts,g.template_coeff,-1)
    total_pairs=0
    def test(n,size,emit,extra=()):
        nonlocal total_pairs
        ranks={0,size-1,*extra}
        ranks.update(rng.randrange(size) for _ in range(5 if n>10000 else 18))
        words=[emit(i) for i in sorted(ranks)]
        check(all(len(x)==n and all(0<=z<7 for z in x) for x in words),'word format')
        for x,y in combinations(words,2):
            check(any((a-b)%7 in {2,3,4,5} for a,b in zip(x,y,strict=True)), 'separated samples')
        total_pairs+=comb(len(words),2)
    # Cross every transition involving a hole, on both sides of the boundary.
    ends=enc.ends[g.direct_root]
    special={p+offset for i,(term,p) in enumerate(zip(g.direct_rows,ends,strict=True))
             if any(u in g.fillings for u in term)
             for p in (p,ends[i-1] if i else 0) for offset in (0,-1) if 0<=p+offset<direct}
    test(350,direct,enc.short,special)
    for n in (0,1,69,70,71,140,213):
        sizes,_=enc.schedule(n,False)
        reject(enc.generated,n,-1)
        reject(enc.generated,n,sizes[-1])
        borders=set()
        if n==140:
            end=0
            for _,h,m in enc.parts[-1]:
                start=end
                end+=m*sizes[n-70+h]
                if h:
                    borders.update(p+i for p in [start,end] for i in (0,-1) if 0<=p+i<sizes[n])
            check(end==sizes[n],'partition of recursive ranks')
        test(5*n,sizes[-1],lambda k:enc.generated(n,k),borders)
    saved=read(DATA/'finite.json')
    d=read(DATA/'verified.json')
    check(record(a['result'],d,b['result'])==saved,'finite sizes and policy')
    sizes,choices=enc.schedule(8400,True)
    check(sizes[8400]==int(saved['M_hex'],16),'encoder size')
    check(sizes[140]==int(saved['size700']),'size at 700')
    check(choices[70]==70,'direct start')
    for n in (70,140,8400):
        test(5*n,sizes[n],lambda k:enc.generated(n,k,practical=True))
    check(enc.generated(70,direct-1,practical=True)==enc.short(direct-1),'direct access')
    print('PASS',b['result']['renewal']['lower'],'recursive inequality, 18 replayed counts,')
    print('direct and recursive encoders, rejection controls and',total_pairs,'sampled message pairs')


def refinement_tests(enc,rng):
    from interior import validate
    from renewal import scaled
    g=enc.g
    doc=read(DATA/'interior.json')
    rec=doc['result']
    check(rec==enc.refinement,'encoder refinement')
    check((rec['edits'],rec['paths'],rec['uses'],rec['cells'],rec['changed_rows'])==
          (20,148,2538,394,277),'placement totals')
    check(len(rec['coefficients'])==25 and rec['pairs']==87571,'counts')
    check(g.interior_mass==sum(x*367**(d//5) for d,x in g.interior_coeff.items()),
          'concrete internal filling')
    a,b=map(int,(rec['numerator'],rec['scale']))
    check(scaled(g.template_coeff,a,b)<a**350<scaled(g.interior_coeff,a,b),
          'order of the two roots')
    expected=(int(rec['lower'].replace('.',''))+1)
    check(scaled(g.interior_coeff,expected,10**36)<expected**350,'root upper endpoint')
    # An address must end at an eligible leaf and name the right token.
    for kind in ('bad path','repeat cell','wrong token','bad coefficient'):
        bad=deepcopy(doc)
        change=bad['instructions'][0]
        if kind=='bad path':change[2][0][0]=10**6
        if kind=='repeat cell':change[3].append(change[3][0])
        if kind=='wrong token':change[1]=-1
        if kind=='bad coefficient':bad['result']['coefficients']['10']='0'
        reject(validate,g,bad)
    validate(g,doc)
    check(len(g.rows)==len(enc.ends),'unchanged graph after controls')
    samples=0
    def test(n,practical,extra=()):
        nonlocal samples
        sizes,choices=enc.schedule(n,practical,True)
        size=sizes[n]
        emit=lambda k:enc.generated(n,k,practical=practical,refined=True)
        reject(emit,size)
        reject(emit,-1)
        ranks={0,size-1,size//2,*extra}
        ranks.update(rng.randrange(size) for _ in range(4 if n>1000 else 13))
        words=[emit(k) for k in sorted(ranks)]
        check(all(len(w)==5*n and all(0<=t<7 for t in w) for w in words),'output alphabet')
        for x,y in combinations(words,2):
            check(any((a-b)%7 in {2,3,4,5} for a,b in zip(x,y,strict=True)),'output collision')
            samples+=1
    # Both sides of every layer transition, including endpoints where
    # a large number of continuations share exactly the same history.
    ns=140
    sizes,_=enc.schedule(ns,False,True)
    boundary=set()
    end=0
    for _,h,c in enc.parts[-2]:
        start=end
        end+=c*sizes[ns-70+h]
        boundary.update(k for t in (start,end) for k in (t-1,t) if 0<=k<sizes[ns])
    check(end==sizes[ns] and sizes[70]==g.interior_mass,'sum of ranks')
    for n in (0,1,69,70,71,ns,213):
        test(n,False,boundary if n==ns else ())
    saved=read(DATA/'extended.json')
    sizes,picks=enc.schedule(8400,True,True)
    new=saved['crossing']
    check(sizes[140]==int(saved['size700']) and sizes[8400]==int(saved['M_hex'],16)
          and sizes[new['dimension']//5]==int(new['M_hex'],16),'extended ranks')
    check(picks[1:140]==saved['first_choices'] and
          ''.join(str(-x) for x in picks[140:])==saved['families'],'policy')
    for n in (70,140,new['dimension']//5,8400):test(n,True)
    print('PASS',rec['lower'],'internal template family and',samples,
          'additional sampled pairs',flush=True)



def split_tests(enc,rng):
    """Check the self-contained split expression, then test its rank cuts."""
    from forest import test
    from renewal import scaled
    doc=read(DATA/'forest.json')
    rec=doc['result']
    enc.attach_forest()
    g=enc.g
    check(enc.forest==rec and len(g.rows)==len(enc.ends),'expression attached')
    check((rec['nodes'],rec['rows'],rec['internal_pairs'],rec['histogram'])==
          (597,626,1566,[88073,61268,32123,7846,3675,2640]),'split pair totals')
    check(len(g.forest_coeff)==35 and g.forest_mass==sum(c*367**(h//5)
          for h,c in g.forest_coeff.items()),'split support')
    a=int(rec['lower'].replace('.',''))
    b=10**36
    check(scaled(g.interior_coeff,a,b)<a**350<scaled(g.forest_coeff,a,b)
          and scaled(g.forest_coeff,a+1,b)<(a+1)**350,'split rate')
    for kind in ('zero','missing','cycle','repeated','profile'):
        altered=deepcopy(doc)
        nodes=altered['instructions']['nodes']
        rows=altered['instructions']['rows']
        if kind=='zero':nodes[0]=['star',0]
        if kind=='missing':nodes.append(['base',0])
        if kind=='cycle':nodes[3][0][0]=3
        if kind=='repeated':nodes[3][1]=nodes[3][0][:]
        if kind=='profile':altered['result']['lower']='3'
        reject(test,altered,g.sides,g.links,enc.refinement)

    witness=read(DATA/'split.json')
    sizes,choices=enc.schedule(8400,True,forest=True)
    check(sizes[8400]==int(witness['M_hex'],16) and sizes[140]==int(witness['size700']),
          'split cardinalities')
    check(choices[1:140]==witness['first_choices'] and
          ''.join(str(-i) for i in choices[140:])==witness['families'],'split policy')
    count=0
    for n,practical in [(0,False),(69,False),(70,False),(71,False),(140,False),
                         (211,False),(140,True),(8400,True)]:
        sizes,choices=enc.schedule(n,practical,forest=True)
        size=sizes[n]
        emit=lambda i:enc.generated(n,i,practical=practical,forest=True)
        reject(emit,-1)
        reject(emit,size)
        samples={0,size//2,size-1}
        samples.update(rng.randrange(size) for _ in range(4 if n>1000 else 9))
        if not practical and n in (70,140):
            interval=0
            for _,h,c in enc.parts[-3]:
                interval+=c*sizes[n-70+h]
                if interval<size:samples.update([interval-1,interval])
            check(interval==size and sizes[70]==g.forest_mass,'split rank boundaries')
        words=[emit(i) for i in sorted(samples)]
        check(all(len(w)==5*n and all(0<=d<7 for d in w) for w in words),'split alphabet')
        for x,y in combinations(words,2):
            check(any((a-b)%7 in (2,3,4,5) for a,b in zip(x,y,strict=True)),'split collision')
            count+=1
    print('PASS split expression',rec['lower'],'and',count,'sampled pairs',flush=True)


def main():
    doc = read(DATA / "code.json.gz")
    report = verify(*unpack(doc), doc["M"], doc["lower"], doc["switches"],
                    doc["variants"], doc["links"], doc["copies"])
    check(json.loads(json.dumps(report)) == read(DATA / "verified.json"), "report")
    placements(doc,report)
    initial_witness(doc,report['side_counts'])
    changes=doc["switches"]
    check(len(changes)==43,"number of substitutions")
    initial=Grammar(report["side_counts"])
    base=initial.mass
    decimal=3258840795535938242799773966346
    check(decimal**700 < base*10**21000 < (decimal+1)**700,"rate before substitutions")
    middle=Grammar(report["side_counts"],changes).mass
    before=3258840827669264950321601070159
    check(before**700 < middle*10**21000 < (before+1)**700,"rate with ordinary substitutions")
    stage=Grammar(report["side_counts"],changes,doc["variants"],doc["links"]).mass
    pivot=3258840828731223554563197773125
    check(pivot**700 < stage*10**21000 < (pivot+1)**700,"rate before row changes")
    old_count=preceding(doc,report['side_counts'])
    check(base**700 < middle**700 < old_count**700 < stage**700 < int(doc["M"])**700,
          "successive gains")
    interim = earlier(doc,report['side_counts'])
    check(old_count**700 < interim**700 < int(doc["M"])**700, 'earlier row placement')
    placement = replay(doc,report['side_counts'],'placement')
    check(placement['copies'][:25]==read(DATA/'earlier.json.gz')['copies'], 'old copy prefix')
    mid = Grammar(report['side_counts'],changes,doc['variants'],placement['links'],placement['copies'][:29])
    m = int(doc["M"])
    check(interim**700 < mid.mass**700 < int(placement['M'])**700 < m**700,'last gains')
    a = 3258840853778987864266769119550
    check(a**700 < mid.mass*10**21000 < (a+1)**700, 'two new columns')
    observed={}
    for token,*address in changes:
        s=initial.tokens[token]
        check(initial.widths[s]==175 and len(address)%2==0,"token width")
        offset=0
        for a,b in zip(address[::2],address[1::2],strict=True):
            r=initial.rows[s][a]
            offset+=sum(initial.widths[c] for c in r[:b])
            s=r[b]
        kind,name=initial.leaves[s]
        v=observed.setdefault((offset,int(name)),[0,0])
        v[("outside","inside").index(kind)]+=1
    check(observed=={(0,2):[9,5],(0,3):[4,2],(0,4):[4,2],
                     (40,6):[4,1],(120,3):[8,4]},"switch table")
    check([5,11,1,0,0,2,0] in changes,"switch example")
    reject(initial.substitute,initial.tokens[5],[([11,1,0,0,2,0], None)]*2)
    reject(initial.substitute,initial.tokens[5],[([11,1], None)])
    def simultaneous(paths):
        if not paths:
            return 0
        if not paths[0]:
            check(len(paths)==1,"overlapping switch paths")
            return 1
        children={}
        for a,b,*tail in paths:
            children.setdefault(a,{}).setdefault(b,[]).append(tail)
        return max(sum(simultaneous(parts) for parts in cols.values())
                   for cols in children.values())
    marks={t:simultaneous([p[1:] for p in changes if p[0]==t])
           for t in {p[0] for p in changes}}
    check(marks==dict.fromkeys([5,67,71,72,73,74],1),"switch additivity")
    variants=doc["variants"]
    check({k:len(v) for k,v in variants.items()}=={"3,alt":104,"4,alt":18},"variant counts")
    combined=list(changes)
    levels={}
    for key,paths in variants.items():
        combined.extend(paths)
        for token,*address in paths:
            s=initial.tokens[token]
            width=initial.widths[s]
            offset=0
            for a,b in zip(address[::2],address[1::2],strict=True):
                r=initial.rows[s][a]
                offset+=sum(initial.widths[c] for c in r[:b])
                s=r[b]
            kind,name=initial.leaves[s]
            check(key==name+",alt","variant label")
            v=levels.setdefault((key,width,offset),[0,0])
            v[("outside","inside").index(kind)]+=1
    check(levels=={("3,alt",55,0):[1,1],("4,alt",55,0):[3,3],
                   ("3,alt",80,45):[22,15],("3,alt",175,0):[5,3],
                   ("3,alt",175,85):[37,20],("4,alt",175,120):[8,4]},"variant table")
    check(len({tuple(p) for p in combined})==165,"distinct addresses")
    check(max(simultaneous([p[1:] for p in combined if p[0]==t]) for t in
              {p[0] for p in combined})==2,"nonlinear substitutions")
    t,*a=variants["3,alt"][0]
    reject(initial.substitute,initial.tokens[t],[(a,"4,alt")])
    reject(initial.substitute,initial.tokens[t],[(a,None),(a,"3,alt")])
    # The four cuts sacrifice total mass to enlarge the outside part.
    for k,dj,dq in [("3",2048,46976),("4",2084864,39486400),
                    ("5",1416904704,22582906880),("6",801656004608,10932089920448)]:
        j,q=report["side_counts"][k]
        check(tuple(report["side_counts"][k+",alt"])==(j-dj,q+dq),"trade-off")
    old = read(DATA / "replays.json")
    check(old[next(reversed(old))]["M"] == read(DATA / "comparison.json")["M"], "wrong comparator")
    prev, length = 134753, 10
    for name, entry in old.items():
        k, e = int(entry["M"]), entry["dimension"]
        check(k ** length > prev ** e, "nonincreasing replay at "+name)
        prev, length = k, e
        check(int(doc["M"]) ** e > k ** report["dimension"], "failed comparison "+name)
        p = int(entry["lower"].replace(".", ""))
        check(p**e < k * 10**(30*e) < (p+1)**e, "prior bracket")
    check(int(doc["M"])**10 > 134753**700, "length-ten comparison")
    first = read(DATA / "first.json")
    m0 = int(first["M"])
    check(length == first["dimension"] == 700, "predecessor dimensions")
    check(int(doc["M"])**700 > m0**700 > prev**700, "predecessor comparison")
    b = int(first["lower"].replace(".", ""))
    check(b**700 < m0*10**21000 < (b+1)**700, "first code bracket")

    du = read(DATA / 'du.json')
    e,k = du['dimension'],int(du['M'])
    v = int(du['lower'].replace('.',''))
    check(e==700 and v**e < k*10**(40*e) < (v+1)**e,'Du bracket')
    check(m**e > k**700 and old_count**e > k**700 and k**length > m0**e,
          'cross powers for Du')
    # Match the replayed parent with the earlier ledger entry.
    claim=read(DATA / 'reported-kawane.json')
    e,k = claim['dimension'],int(claim['M'])
    v=int(claim['lower'].replace('.',''))
    check(e==700 and v**e<k*10**(30*e)<(v+1)**e, 'reported bracket')
    for name,sign in [('x002',1),('ahmed',-1)]:
        other=old[name]
        check(sign * (k**other['dimension'] - int(other['M'])**e)>0, 'reported order '+name)
    check(m**e>k**700, 'reported comparison')
    copies=read(DATA/'wright.json')
    parent,extension=copies['kawane'],copies['wright']
    check(parent['sha256']==claim['certificate_sha256'] and parent['M']==claim['M'] and
          parent['lower']==claim['lower'],'parent and ledger')
    check(k**700<int(extension['M'])**700<int(old['ahmed']['M'])**700,'width-seven extension')
    j,q=parent['side_counts']['7']
    check(extension['side_counts']['7']==[j+31141760,q],'weight of two extra products')
    reject(physical_rows,[(0,),(6,)],[(0,),(1,)])
    reject(physical_rows,[(2,)],[(0,0),(0,0)])
    physical_rows([(0,),(6,),(2,)],[(0,0),(1,2)])
    # Critical orientation test. Without the prescribed turn these three
    # points all meet N, and in particular a specific word of NNN.
    raw, nnn = (16580,16580,15730), (1789,1789,1323)
    check(all(x in SEED[0] for x in raw) and all(x in SEED[1] for x in nnn), "seed")
    check(all((near(1<<x)>>y)&1 for x,y in zip(raw,nnn)), "raw control")
    check([mask(turn(x)) for x in raw] == [1,1,2], "orientation")
    check(first["side_counts"]["3"] == [49496015,12847295], "prior projection")
    example()
    partition()
    reject(physical,(0,1))
    reject(physical,(0,6))
    reject(physical,(0,0))
    reject(physical,(16807,))
    reject(separated_rows,[(1,2),(1,2)],lambda a,b:a!=b)
    reject(separated_rows,[(1,2),(2,)],lambda a,b:a!=b)

    enc=Encoder()
    reject(enc.word,-1)
    reject(enc.word,enc.size)
    rng=Random(700)
    transitions=enc.ends[enc.g.root]
    ranks={0,1,enc.size-2,enc.size-1}
    for p in rng.sample(transitions[:-1],32):
        ranks.update((p-1,p))
    ranks.update(rng.randrange(enc.size) for _ in range(50))
    words=[enc.word(i) for i in sorted(ranks)]
    for x,y in combinations(words,2):
        check(any((a-b)%7 in {2,3,4,5} for a,b in zip(x,y,strict=True)), "encoder sample")
    template_tests(enc,old,rng)
    refinement_tests(enc,rng)
    split_tests(enc,rng)
    print("PASS",report["lower"],"full implicit separation, cross powers, orientation and",
          len(words),"sampled messages")


if __name__=="__main__":
    main()
