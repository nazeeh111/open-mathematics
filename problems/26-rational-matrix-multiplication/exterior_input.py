"""Clear term scales consistently and reduce a rational seed modulo three."""
from pathlib import Path
import sys
from flips import load
from local_rank import mod3

if __name__=='__main__':
    for forms,scale in load(Path(sys.argv[1])):
        for axis,row in enumerate(forms):
            print(*(x*(mod3(scale) if axis==0 else 1)%3 for x in row))
