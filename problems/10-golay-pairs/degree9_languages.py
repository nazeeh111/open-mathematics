"""Classify exactly each admitted primitive degree-nine modular sign language."""
from hashlib import sha256
import json
from math import gcd
from itertools import product
from pathlib import Path
import low_degree as L
import global_filters as G
from filter_blocks import correlation
from p5_filter_study import block_columns, compare_block_language, gram_signature, shortest_blocks, signs, known_small, signed_masks


def seq_golay(w):
    a,b=zip(*w)
    return all(correlation(a,a,j)+correlation(b,b,j)==0 for j in range(1,len(a)))


def study(p,w,n,known):
    root=G.root_minus_one(p)
    graph=L.graph(w,p,root)
    blocks=shortest_blocks(graph,n)
    assert blocks
    for q in blocks:
        G.verify_word(q,w,p,root)
    counterexample,accepted,visited=compare_block_language(graph,blocks)
    gram=gram_signature(block_columns(blocks),n)
    spacing=gcd(*(j for j,a in enumerate(w) if j and a))
    u=w[::2]
    mu=w[-1]
    assert tuple(mu*v%p for v in reversed(u))==w[1::2]
    quartic=shortest_blocks(L.graph(u,p,pow(mu,-1,p)),10)
    sign=1 if mu==root else -1
    doubled={tuple(letter for a,b in q for letter in ((a,sign*a),(b,-sign*b))) for q in quartic}
    assert doubled==blocks
    families={name for q in blocks for name,(size,pairs) in known.items()
              if size==n and signed_masks(q) in pairs}
    assert len(families)==1
    family=next(iter(families))
    assert family in ("10-I-doubled","10-II-doubled")
    assert all(signed_masks(q) in known[family][1] for q in blocks)
    assert len(blocks)==4 and counterexample is None and gram==[{0:20},{0:20},{}]
    return dict(prime=p,filter=w,block_seed_family=family,quartic_parent=u,interleave_root=mu,spacing=spacing,degree_after_compression=(len(w)-1)//spacing,
                shortest=n,blocks=sorted(signs(q) for q in blocks),
                golay_blocks=sum(seq_golay(q) for q in blocks),word_graph_states=len(graph[1]),
                trie_product_states=visited,
                language_equals_shortest_concatenations=(counterexample is None),
                difference=signs(counterexample) if counterexample is not None else None,
                difference_accepted_by_filter=accepted,gram=gram)


def reciprocal_restorations(older, current):
    """Rebuild every raw accepted filter from unique primitive quotient v."""
    goal=current["degree"]
    restored=[]
    summary={}
    for r in [*older,current]:
        e=r["degree"]
        k=goal-e
        for p,v,n in r["primitive_admitted"]:
            for top in ((1,-1) if k else (1,)):
                # Interior coefficients below the midpoint, plus the midpoint
                # itself when reciprocal (the antireciprocal midpoint is 0).
                free=[i for i in range(1,k) if 2*i<k or (2*i==k and top==1)]
                for vals in product(range(p),repeat=len(free)):
                    h=[0]*(k+1)
                    h[0]=1
                    h[k]=top%p
                    for i,x in zip(free,vals):
                        h[i]=x
                        h[k-i]=(top*x)%p
                    assert all(u==top*t%p for u,t in zip(h,reversed(h)))
                    w=[0]*(goal+1)
                    for i,x in enumerate(v):
                        for j,y in enumerate(h):
                            w[i+j]=(w[i+j]+x*y)%p
                    restored.append([p,w,e,n])
                    code=f"{p},{e}"
                    summary[code]=summary.get(code,0)+1
    assert sorted(restored)==sorted(current["admitted"])
    return summary


if __name__=="__main__":
    original=Path("degree9-filters.results.json")
    current=json.loads(original.read_text())["result"]
    older=json.loads(Path("global_filters.results.json").read_text())["degrees"]
    restored=reciprocal_restorations(older,current)
    inputs=current["primitive_admitted"]
    predicted=set()
    for p,u,size in older[3]["primitive_admitted"]:
        assert p==5 and size==10
        for mu in (2,3):
            predicted.add(tuple(x for a,b in zip(u,reversed(u)) for x in (a,mu*b%5)))
    assert predicted=={tuple(w) for p,w,n in inputs if p==5} and len(inputs)==len(predicted)==16
    known=known_small()
    results=[]
    for p,w,n in inputs:
        result=study(p,tuple(w),n,known)
        print(p,w,n,len(result["blocks"]),result["language_equals_shortest_concatenations"],
              result["gram"],flush=True)
        results.append(result)
    files=["degree9_languages.py","low_degree.py","global_filters.py","p5_filter_study.py","filter_blocks.py","deflate.py","global_filters.results.json"]
    Path("degree9-language-results.json").write_text(json.dumps(
        dict(provenance={f:sha256(Path(f).read_bytes()).hexdigest() for f in files},
             input_sha256=sha256(original.read_bytes()).hexdigest(),restored_by_prime_degree=restored,filters=results),
        indent=2)+"\n")
