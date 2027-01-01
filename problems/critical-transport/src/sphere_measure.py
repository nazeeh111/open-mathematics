"""Pass only control settings to the independent magnet."""
import csv,itertools,subprocess
if __name__=='__main__':
    data=list(csv.DictReader(open('results/sphere_forecasts.csv')))
    lines=[]
    for ids,g in itertools.groupby(data,lambda r:(r['d'],r['L'],r['rule'])):
        block=list(g)
        lines.append(' '.join((*ids,str(len(block)))))
        for r in block:lines.append(' '.join(r[c] for c in ('W','a','b')))
    subprocess.run(['build/spherical'],input='\n'.join(lines)+'\n',text=True,check=True)
