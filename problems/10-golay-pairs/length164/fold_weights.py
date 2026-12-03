"""Weight distribution of the two cyclic codes used in the length-164 bound."""
from collections import Counter
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from even_factors import factors_squarefree


def weights(f):
    n=41
    dim=n-f.bit_length()+1
    counts=Counter()
    word=0
    for i in range(1<<dim):
        if i:
            word ^= f << ((i&-i).bit_length()-1)
        counts[word.bit_count()]+=1
    return dict(sorted(counts.items()))


if __name__=='__main__':
    f,g=sorted(factors_squarefree((1<<41)-1))
    wf,wg=weights(f),weights(g)
    assert wf==wg and set(wf)=={0,41,*range(9,33)}
    print(json.dumps(dict(f=hex(f),g=hex(g),counts=wf)))
