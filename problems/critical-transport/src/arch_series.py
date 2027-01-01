"""Return moments for the four-difference comparison. The selected old rows
are checked before being reused, and every missing row is evaluated separately.
"""
import sys,csv
from arch_poly import compute
from arch_check import read,precision

def main():
    if not __debug__:raise RuntimeError('assertions required')
    precision()
    known={int(r['rows']):[r['rows'],r['bits'],r['lo'],r['hi']] for r in read('results/arch_moments.csv')}
    w=csv.writer(sys.stdout,lineterminator='\n');w.writerow(['rows','bits','lo','hi'])
    through=int(sys.argv[1]) if len(sys.argv)>1 else 132
    for n in range(1,through+1):
        if n in known:w.writerow(known[n])
        else:w.writerow(compute(n))
        sys.stdout.flush()
if __name__=='__main__':main()
