"""Screen unbounded framings on canonical low-crossing square-knot analogues."""
from itertools import product
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'bands'))
from search import Band, add_one_band, alexander_data, band_paths, goeritz, normalize_crossing_labels
import snappy


def main():
    target=snappy.Link('K11n36')
    goal=alexander_data(target)
    for crossing,count in [(3,1),(4,1),(5,2),(6,3),(7,7),(8,21)]:
        for index in range(1,count+1):
            if (crossing,index)==(8,17):
                continue
            name=f"{crossing}_{index}"
            base=snappy.Link(name)
            source=base.connected_sum(base.mirror())
            normalize_crossing_labels(source)
            determinant=abs(int(goeritz(source)[0].matdet()))
            step=2*determinant
            families=trials=polynomial_hits=0
            for path in band_paths(source,1):
                if path[-1].strand_label() in {s.strand_label() for s in path[1:-1]}:
                    continue
                coords=[(s.crossing.label,s.strand_index) for s in path]
                a,z=path[0],path[-1]
                p=int((a==a.oriented())!=(z==z.oriented()))
                for over in product((False,True),repeat=len(path)-2):
                    def knot(n):
                        return add_one_band(source,Band(coords,over,p+2*n))
                    u,v=(abs(int(goeritz(knot(n))[0].matdet())) for n in (0,1))
                    offset,={x for x in (-u,u) if abs(x+step)==v}
                    families+=1
                    for unit in (-67,67):
                        n,rem=divmod(unit-offset,step)
                        if rem:
                            continue
                        trials+=1
                        candidate=knot(n)
                        co=alexander_data(candidate)
                        if co!=goal and [-x for x in co]!=goal:
                            continue
                        polynomial_hits+=1
                        print(json.dumps(dict(name=name,coords=coords,over=over,twist=p+2*n,
                            target_matches=[m.name() for m in candidate.exterior().identify(extends_to_link=True)],
                            output_pd=candidate.PD_code())),flush=True)
            print(json.dumps(dict(name=name,source_det=determinant,families=families,
                                  determinant_matches=trials,polynomial_hits=polynomial_hits)),flush=True)


if __name__=='__main__':
    main()
