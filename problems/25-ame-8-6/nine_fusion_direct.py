"""Independently expand sampled Fourier rows by summing all exterior amplitudes."""
import sys
from itertools import combinations, product
import numpy as np
from nine_projection_direct import amplitudes, matrices, ROOTS

def main():
    data = matrices()
    seen = set()
    for line in sys.stdin:
        if not line.startswith("S "):
            continue
        row = list(map(int, line.split()[1:]))
        d,e,f = row[:3]
        sites,u,v = row[3:7],row[7:11],row[11:15]
        compressed = np.array(row[15:]).reshape(4,4,9)
        key = (d,e,f)
        assert key not in seen
        seen.add(key)
        exterior = sorted(set(range(9)) - {d,e,*sites})
        pair = np.array(list(product(range(6),repeat=2)))
        labels = np.zeros((9,36,216),dtype=np.int32)
        labels[d],labels[e] = pair[:,0,None],pair[:,1,None]
        pair_phases = amplitudes(labels,*data)
        for k,site in enumerate(exterior):
            labels[site] = (np.arange(216)//6**k)%6
        labels[sites] = np.array(u)[:,None,None]
        ket = ROOTS[(amplitudes(labels,*data)-pair_phases)%6]
        labels[sites] = np.array(v)[:,None,None]
        bra = ROOTS[(pair_phases-amplitudes(labels,*data))%6]
        actual = ket @ bra.T % 7
        binary = 2*(pair[:,0]//3)+pair[:,1]//3
        y = pair%3
        delta = (y[:,None,:]-y[None,:,:])%3
        predicted = compressed[binary[:,None],binary[None,:],3*delta[:,:,0]+delta[:,:,1]]
        predicted = predicted*ROOTS[(2*(y @ [f//3,f%3]))%6] % 7
        nonzero = np.flatnonzero(predicted)
        assert nonzero.size
        i = nonzero[0]
        scale = int(actual.flat[i])*pow(int(predicted.flat[i]),-1,7)%7
        assert scale and np.array_equal(scale*predicted%7,actual)
    assert len(seen)==36*9
    print("324 Fourier rows agreed with direct contraction in all 1296 entries")

if __name__=="__main__":
    main()
