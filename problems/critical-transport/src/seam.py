"""Run the rounded-down integer transfer. The input bracket is proved by squaring."""
from math import isqrt
import subprocess,sys
def main():
    d=1<<60
    x=isqrt(d*d-isqrt(d**4//2)-1)
    # x_c^2 = 1-1/sqrt(2). The checks use only integers.
    assert d//2<x<x+1<d
    assert 2*(d*d-x*x)**2>d**4>2*(d*d-(x+1)**2)**2
    print('integer fugacity numerator',x,file=sys.stderr)
    subprocess.run(['build/seam'],input=str(x)+'\n',text=True,check=True)
if __name__=='__main__':main()
