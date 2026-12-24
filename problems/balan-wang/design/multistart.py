"""Run or resume the 49 generic starts, and summarize every start in a CSV."""
import argparse
import csv
from pathlib import Path
from search import design


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dir',type=Path,default=Path('.runs/opt'))
    p.add_argument('--dimensions',nargs='+',type=int,default=list(range(2,9)))
    args=p.parse_args()
    table=[]
    for m in args.dimensions:
        for name,count in [('harmonic',1),('tight',2),('gaussian',4)]:
            for seed in range(count):
                path=args.dir/f'm{m}-{name}-{seed}.json'
                scores=design(m,name,seed,60,80,path)
                if len(scores)!=7 or any(a>b+1.e-10 for a,b in zip(scores,scores[1:])):
                    raise ValueError(f'bad history at {path}')
                table.append([m,name,seed]+[format(s,'.12g') for s in scores])
                print(m,name,seed,scores[-1],flush=True)
    with (args.dir/'multistart.csv').open('w',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow('m kind seed initial stage1 stage2 stage3 stage4 stage5 polish'.split())
        writer.writerows(table)


if __name__=='__main__':
    main()
