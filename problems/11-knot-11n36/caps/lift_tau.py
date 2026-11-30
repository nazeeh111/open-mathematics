"""Certify the nonzero-tau covering knot for the exceptional all-unknot link."""
import json
from pathlib import Path
import regina
import snappy

HERE=Path(__file__).resolve().parent
SOURCE='uabcdefghijbckglmnoplqruadsfqreskhptnjiotmRQwfzjl3Y1ssBg'


def exact_starts():
    snappy.set_rand_seed(913)
    regina.RandomEngine.reseedWithDefault()
    link=snappy.Link(regina.Link.fromSig(SOURCE).pdData())
    for i in range(2):
        sub=link.sublink(i)
        r=regina.Link.fromPD(sub.PD_code(min_strand_index=1))
        r.simplifyExhaustive(0,1)
        assert r.countComponents()==1 and r.size()==0
    # Both choices of branched component give ambient S^3.
    orb=link.exterior()
    orb.dehn_fill([(2,0),(2,0)])
    starts=[]
    for child in orb.covers(2,cover_type='cyclic'):
        if child.num_cusps()!=3:
            continue
        fills=child.cusp_info('filling')
        assert list(fills).count((1,0))==1 and list(fills).count((2,0))==2
        discard,keep=[i for i,s in enumerate(fills) if s==(2,0)]
        child.dehn_fill((1,0),discard)
        child.dehn_fill((0,0),keep)
        m=child.filled_triangulation([j for j in range(3) if j!=keep])
        tr=regina.Triangulation3(m._to_string())
        tr.simplify()
        starts.append(tr.isoSig())
    assert len(starts)==2
    pd=json.loads((HERE/'lift-pd.json').read_text())
    knot=snappy.Link(pd)
    assert len(knot.link_components)==1
    exterior=regina.Link.fromPD([[v+1 for v in row] for row in pd]).complement(True)
    return starts,exterior.isoSig(),knot


def replay(start,moves):
    for (kind,index,*args),expected in moves:
        tr=regina.Triangulation3.fromIsoSig(start)
        if kind=='44':
            axis,=args
            assert tr.move44(tr.edge(index),axis)
        elif kind=='20':
            assert tr.move20(tr.edge(index))
        elif kind=='23':
            assert tr.pachner(tr.triangle(index))
        else:
            assert kind=='32' and tr.pachner(tr.edge(index))
        start=tr.isoSig()
        assert start==expected
    return start


def main():
    starts,target,knot=exact_starts()
    (a,first),(b,second)=json.loads((HERE/'lift-moves.json').read_text())
    assert a in starts and b==target
    assert replay(a,first)==replay(b,second)
    tau=knot.knot_floer_homology()['tau']
    assert abs(tau)==1
    print('Both possible branched components are unknots.')
    print(f'Exact exterior match after {len(first)} and {len(second)} moves.')
    print('Covering-knot |tau|:',abs(tau))


if __name__=='__main__':
    main()
