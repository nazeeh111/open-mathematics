"""Check the complete spectrum of a newly constructed cover and both frozen samples."""
from ast import literal_eval
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"surgery"))
from torsion import CANDIDATE, branched_cover, spectrum
from fold import candidates


def check(prime,root,values):
    shapes = {tuple(a) for _,_,_,a in candidates(prime,root,values)}
    assert len(shapes) == 2
    assert {2*sum(i*i*a for i,a in enumerate(shape)) for shape in shapes} == {344,478}
    retained = [shape for shape in shapes if 2*sum(i*i*a for i,a in enumerate(shape))==344]
    assert retained == [tuple(CANDIDATE)]


if __name__=="__main__":
    for p in (269,1609):
        root,values = literal_eval((HERE/f"spectrum-{p}.txt").read_text())
        check(p,root,values)
    cover=branched_cover("11n36")
    assert str(cover.homology())=="Z_67"
    check(269,*spectrum(cover,269))
    print("Both frozen spectra and the complete fresh cover give the same two lifts; Casson selects genus 24.")
