"""Emit exact, integer-only certificates for the local residual words."""
from pathlib import Path
import argparse

ROOT=Path(__file__).resolve().parent


def matching_pairs(word):
    for a in range(len(word)):
        for b in range(a+1,len(word)):
            for k in range(1,min(b-a,len(word)-b)+1):
                if word[a+k-1] != word[b+k-1]:
                    break
                yield a,b,k


def vector(values):
    return '['+', '.join(map(str,values))+']'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verify-only', action='store_true')
    args=ap.parse_args()
    words=dict(line.split() for line in (ROOT/'certificates/residual-word-indices.tsv').read_text().splitlines())
    groups=[[] for _ in range(6)]
    data=(ROOT/'certificates/residual-weights.tsv').read_text().splitlines()
    if len(data)!=len(words):
        raise ValueError('Every residual word requires one certificate')
    for expected,line in enumerate(data):
        idx,den,encoded=line.split('\t')
        if int(idx)!=expected: raise ValueError('Missing or reordered certificate index')
        word=words[idx]
        ws=list(map(int,encoded.split()));d=int(den)
        if len(ws)!=len(word) or d<=0 or sum(ws)<=5*d:raise ValueError('Invalid total weight')
        for a,b,k in matching_pairs(word):
            if sum(ws[a:a+k])+sum(ws[b:b+k])>d:raise ValueError((idx,a,b,k))
        lines=groups[expected//30]
        lines.extend([f'def word_{idx} : List Nat := {vector(word)}',
                f'def stream_{idx} (j : Nat) : Nat := word_{idx}[j]?.getD 0',
                f'private def mass_{idx} (j : Nat) : Int := ({vector(ws)} : List Int)[j]?.getD 0',
                f'theorem reject_{idx} : ¬ Upper.PairedFactor stream_{idx} 0 {len(word)} := by',
                f'  apply WeightedResidual.check_reject (weights := mass_{idx}) (D := {d})',
                '  decide +kernel',''])
    if args.verify_only:
        print(f'{len(words)} signed-integer position certificates passed')
        return
    dest=ROOT/'WeightRows';dest.mkdir(exist_ok=True)
    for i,lines in enumerate(groups):
        (dest/f'Row{i}.lean').write_text('\n'.join(['import WeightedResidual','set_option maxRecDepth 32768','set_option maxHeartbeats 0','namespace Tangrams.WeightWords',*lines,'end Tangrams.WeightWords','']))
    (ROOT/'WeightWords.lean').write_text(''.join(f'import WeightRows.Row{i}\n' for i in range(len(groups))))
    print(f'{len(words)} signed integer certificates verified and emitted')


if __name__=='__main__':main()
