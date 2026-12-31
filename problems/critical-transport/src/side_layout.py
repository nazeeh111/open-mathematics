"""Selection of pairs on the center seam. Regions and mask convention of experiment N."""
from word_layout import sizes,shifts
def targets(k):
    if k==2:return [('test',1,2)]
    return [(s,j,2*k-1-j) for s,j in [('primary',2*k//3),('neighbors',k-1),('edge',1)]]
