"""Summarize empirical performance per independent frame replicate. Standard library."""
import csv
from pathlib import Path
from statistics import median
from math import sqrt
from collections import defaultdict
import sys


def aggregate(path):
    data=defaultdict(dict)
    with path.open() as f:
        for row in csv.DictReader(f):
            key=(int(row['m']),float(row['noise']),row['method'])
            i=int(row['replicate'])
            if i in data[key]:
                raise ValueError('duplicate replicate')
            data[key][i]=row
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow('m noise method frames med_omega med_limit med_typical pooled_rms med_p95 above_point_two design_wins_median design_wins_rms'.split())
    for (m,z,k),rows in sorted(data.items()):
        ref=data[m,z,'design']
        if rows.keys()!=ref.keys() or not rows:
            raise ValueError('replicate mismatch')
        def mid(name):
            return median(float(v[name]) for v in rows.values())
        def wins(name):
            return sum(float(ref[i][name])<float(v[name]) for i,v in rows.items())
        risk=sum(float(v['rms'])**2*int(v['trials']) for v in rows.values())/sum(int(v['trials']) for v in rows.values())
        writer.writerow([m,z,k,len(rows),*(format(x,'.8g') for x in [mid('omega'),mid('local_mse_factor'),mid('median'),sqrt(risk),mid('p95')]),sum(int(v['above_point_two']) for v in rows.values()),wins('median'),wins('rms')])


if __name__=='__main__':
    aggregate(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'data/ensemble.csv')
