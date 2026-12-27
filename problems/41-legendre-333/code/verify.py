"""Check the archived records, independent certificates, and ALL sign examples.

No C++ compiler is required here. Recomputing the exhaustive jobs from
scratch is a separate action performed by replay.py.
"""
from contextlib import redirect_stdout
from io import StringIO
import json
from math import gcd
from pathlib import Path
import re
import runpy

import check_pair
import check_partial
import check_fibers
import fibers
import four
import lift_check
from lift import check as check_projection, project, demand
import graphs
import paley_check
import residuals
import separation
import six
import six37
import symmetric_check
import verify_joins
import walk_search

CODE=Path(__file__).resolve().parent
D=CODE.parent
E=D/'evidence'
EXPECTED={
    'trivial':(1,1,172), 'distinct':(121,211,166),
    'id1-axes':(73,73,160), 'id3-axes':(10,10,186),
    'id4':(121,121,144), 'id5':(211,211,150),
    'id1':(73,73,306), 'id3':(10,10,300)
}


def record(name):
    return json.loads((E/name).read_text())


def check_output(tool,filename):
    buffer=StringIO()
    with redirect_stdout(buffer):
        runpy.run_path(str(CODE/tool),run_name='__main__')
    demand(buffer.getvalue()==(E/filename).read_text(),tool+" output")


def group(x):
    # Independent of the centering formula. Every cyclic permutation of x
    # occurs as a contiguous subword of x+x.
    s=bytes(t+1 for t in x+x)
    return {h for h in range(1,333) if gcd(h,333)==1 and
            bytes(1+x[(i*h)%333] for i in range(333)) in s}


def witnesses():
    check_pair.selftest()
    lags=record('lags.json')
    demand(set(lags)==set(EXPECTED))
    for name,(u,v,errors) in EXPECTED.items():
        pair=record('witnesses/'+name+'.json')
        full=check_pair.check(pair)
        demand(full['sums']==[1,1] and not full['accepted'])
        demand(len(full['failed_lags'])==errors and full['correlations']==lags[name],
               "direct lag check "+name)
        for d in (3,9,37,111):
            check_projection(*(project(x,d) for x in pair))
        for x,g in zip(pair,(u,v)):
            demand(group(x)=={1,g,g*g%333}, "affine group "+name)
        if name not in ('id1','id3'):
            sign=check_partial.check(pair)
            demand(sign['bad_unit_lags']==errors and sign['correlations']==lags[name])
            demand(graphs.defects(*pair)==[s for s in full['failed_lags'] if s<=166])
        if name=='trivial':
            text=paper_source('limits.tex')
            raw=re.findall(r"^[-+]{37}$",text,re.MULTILINE)
            want=[''.join('+' if c==1 else '-' for c in x) for x in pair]
            demand(len(raw)==18 and [''.join(raw[:9]),''.join(raw[9:])]==want)
            demand(lags[name][2]==14)
    print("eight marginal examples checked, six also pass all 116 nonunit lags")
    graphs.verify(record('graphs.json'))
    import profile_audit
    profile_audit.verify()


def paper_source(name):
    # The arXiv bundle has the supporting code and data inside anc/.
    path=D/'paper'/name
    if not path.is_file():
        path=D.parent/name
    return path.read_text()


def margins():
    data=record('blocks.json')
    got=StringIO()
    with redirect_stdout(got):
        second=check_fibers.verify(data)
    demand(got.getvalue()==(E/'block-bounds.txt').read_text(),"margin transcript")
    demand(second==[fibers.bound(p) for p in data],"lift counts disagree")
    src=paper_source('block-data.tex')
    words=re.findall(r"\\texttt\{([0-3]{39})\}",src)
    exponents=list(map(int,re.findall(r"\} & (\d+)\\\\",src)))
    demand(exponents==[z.bit_length()-1 for z in second],"printed exponents")
    idx=[12]*37
    for j in range(36):
        idx[pow(2,j,37)]=j%12
    demand(len(words)==2*len(data))
    for i,x in enumerate(v for p in data for v in p):
        z=words[i]
        expanded=[2*int(z[3*((idx[j%37]+1)%13)+j%3])-3 for j in range(111)]
        demand(x==expanded,"printed block disagrees with data")
    # Recover the non-character example a second time, from the printed
    # difference and column-sum description in a different section.
    section=paper_source('character.tex').split('Constructing the missing projection}')[-1]
    section=section.split(r'\subsection{',1)[0]
    marks=re.findall(r'\((-?\d+),(-?\d+)\)',section)
    sums=re.findall(r'M_[AB]&=\(([0-9,-]+)\)',section)
    demand(len(marks)==10 and len(sums)==2)
    special=next(p for p in data if project(p[0],3)==[-5,-5,11])
    for r,x in enumerate(special):
        m=list(map(int,sums[r].split(',')))
        demand(len(m)==12)
        for j in range(37):
            a,b=map(int,marks[5*r+(idx[j]%4 if j else 4)])
            col=[x[(37*t+75*j)%111] for t in range(3)]
            demand(sum(col)==(m[idx[j]] if j else 1))
            demand((col[0]-col[2],col[1]-col[2])==(2*a,2*b))
    print("confirmed",len(data),"compatible pairs and all printed lift bounds")


def nine():
    # Compare the two methods line by line after putting them in the same units.
    records=(E/'nine.txt').read_text().split('power ')[1:]
    keys=dihedral=fix=orbits=0
    other=[]
    lower=[]
    for block in records:
        lines=block.splitlines()
        power=int(lines[0].split()[0])
        a,b=lines[1].split(),lines[2].split()
        k,o=int(a[1]),int(a[5])
        raw,d,f,n=map(int,b[1:8:2])
        demand(3*n==d+2*f)
        other.append(' '.join(map(str,(power,k,o,raw,d,n))))
        keys+=k
        dihedral+=d
        fix+=f
        orbits+=n
        lower.append(int(next(t for t in lines if t.startswith('minima ')).split()[2]))
    demand(other==(E/'independent-nine.txt').read_text().splitlines())
    demand((keys,dihedral,fix,orbits)==(153050,1208755,88,402977))
    demand(lower==[15,13,9,9,9,5,5,5])
    check_output('check_gap.py','check-gap.txt')
    print("length nine:",orbits,"classes, independent distance test passed")


def counts():
    lines=[s for s in (E/'catalog37.txt').read_text().splitlines() if s.startswith('split ')]
    demand(lines==(E/'independent37.txt').read_text().splitlines())
    demand([int(v.split()[1]) for v in lines]==list(range(13)))
    demand(sum(int(v.split()[-3]) for v in lines)==1777795)
    demand(sum(int(v.split()[-1]) for v in lines)==85285434)
    demand(json.loads(json.dumps(six.catalog()))==record('six.json'))
    six.labelled(record('six.json'))
    print("length 37 under H3: totals agree for all 13 splits")
    print("length 111 under H6: nine classes recomputed")


def walks():
    lines=(E/'walk.txt').read_text().splitlines()
    best=record('walk-best.json')
    keys=set()
    groups=walk_search.START
    for line in lines:
        h,seed,steps,accepted,at,obj,energy,miss=map(int,line.split())
        key=h,seed,steps
        demand(key not in keys and 0<=accepted<=steps and 0<=at<=steps)
        demand(0<obj<=energy and 0<miss<=166)
        keys.add(key)
    demand(keys=={(h,*walk_search.config(j)) for h in groups for j in range(9)})
    for h in groups:
        rows=best[str(h)]
        z=check_pair.check(rows)
        demand(not z['accepted'] and z['sums']==[1,1])
        line=min((t for t in lines if int(t.split()[0])==h),
                 key=lambda s:tuple(map(int,s.split()[-2:])))
        signs=''.join(''.join('+' if c>0 else '-' for c in x)+'\n' for x in rows)
        walk_search.validate(line+'\n'+signs,h,*map(int,line.split()[1:3]))
    print("45 search records and five best outputs checked, no accepted pair")


def verify():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    check_output('audit.py','audit.txt')
    check_output('audit_v2.py','audit-v2.txt')
    verify_joins.verify(E)
    symmetric_check.verify()
    import klein
    klein.verify()
    four.verify()
    table=re.findall(r"\\texttt\{([0-9]{10})\}&\\texttt\{([0-9]{37})\}",paper_source('four.tex'))
    demand(len(table)==6 and {k:four.entries(v) for k,v in table}==record('four-partners.json'),
           "printed order-four table")
    separation.verify(E/'separation.json')
    import agreements
    agreements.verify()
    agreements.six()
    import seven_columns,seven37
    seven_columns.verify()
    seven37.verify()
    import prime43,phases,axes
    prime43.verify()
    import core
    core.verify()
    phases.verify()
    axes.verify()
    import runs
    runs.verify()
    nine()
    import binary_lines
    binary_lines.verify()
    counts()
    six37.verify()
    import mixed,classified,reflection
    mixed.verify()
    classified.verify()
    reflection.verify()
    check_output('normalized9.py','normalized9-bounds.txt')
    check_output('centers.py','centers.txt')
    check_output('other_centers.py','other-centers.txt')
    paley_check.verify()
    import census,proper
    inventory=census.verify(census.read())
    import inversion,power
    inversion.verify(inventory)
    import inversion_more
    inversion_more.verify()
    import quartic,quartic_last
    quartic.verify()
    import check_quartic_last
    check_quartic_last.verify()
    qtxt=paper_source('quartic.tex')
    demand(re.findall(r"\\texttt\{([0-3]{27})\}",qtxt)==[quartic_last.TRIPLES],
           'last quartic case')
    demand(quartic.KEYS[quartic_last.SHAPE[0]] in qtxt,'quartic margin')
    import three_partner
    three_partner.verify()
    import correlations
    correlations.verify()
    import erased_three
    erased_three.verify()
    import transfer
    transfer.verify()
    import inverted
    inverted.verify()
    show=re.findall(r"\\texttt\{([0-9]{6})\}&\$\(([-0-9,]+)\)\$&\\texttt\{([0-3]{18})\}&([0-9]+)&([0-9]+)",paper_source('inverted.tex'))
    ib=inverted.read()
    actual=[]
    for k,(src,_) in ib['records'].items():
        for t in src.splitlines()[:-1]:
            _,x,n,u,p0,p1=t.split()
            actual.append((x,','.join(map(str,ib['profiles'][int(n)])),u,p0,p1))
    demand(sorted(show)==sorted(actual) and len(show)==3,"printed reflected sign rows")
    power.verify()
    import twelve,even_powers
    twelve.verify()
    even_powers.verify()
    import cross_powers
    cross_powers.verify()
    import cubic
    cubic.verify()
    import rational,check_rational
    rational.verify()
    check_rational.verify()
    import quad111
    quad111.verify()
    import sharp
    sharp.verify()
    cf=re.findall(r"\\texttt\{([0-3]{37})\}",paper_source('sharp.tex'))
    expected=[''.join(str((x+3)//2)for x in w)for w in sharp.example()]
    demand(cf==[a[i:i+37]for a in expected for i in range(0,111,37)],
           "printed length-111 cubic example")
    demand(str(sharp.MINIMUM) in paper_source('sharp.tex'),"printed cubic lift bound")
    import quad333
    quad333.verify()
    import diagonal,pure_37,pure_nine
    diagonal.verify()
    pure_37.verify()
    pure_nine.verify()
    import check_four_orbits
    check_four_orbits.verify()
    import quartic_power
    quartic_power.verify()
    import six_lifts
    six_lifts.verify()
    import graph_lifts
    graph_lifts.verify()
    import mixed_ten
    mixed_ten.verify()
    import paley_ten
    paley_ten.verify()
    import distinct
    distinct.verify()
    import orthogonal
    orthogonal.verify()
    import orthogonal_extra
    orthogonal_extra.verify()
    import lag_reflections
    lag_reflections.verify()
    import norms_nine
    norms_nine.verify()
    import one_cases,one_affine
    one_cases.verify()
    one_affine.verify()
    import one_screen
    one_screen.verify()
    import one_divisors
    one_divisors.verify()
    import one_primitive
    one_primitive.verify()
    import transcript_controls,columns
    transcript_controls.verify()
    columns.verify()
    import ternary,unitary_counts,weight_classes
    ternary.verify()
    unitary_counts.verify()
    weight_classes.verify()
    import disagreement_actions
    disagreement_actions.verify()
    import check_disagreement_four
    check_disagreement_four.verify()
    import mask_lifts
    mask_lifts.verify()
    import mask_receipts
    mask_receipts.verify()
    import exchange_lifts, exchange_check
    exchange_lifts.verify()
    exchange_check.verify()
    import symmetric_parity
    symmetric_parity.verify()
    import mask_control
    mask_control.verify()
    import residue_five
    residue_five.verify()
    import eight_templates
    eight_templates.verify()
    import eight_pair
    eight_pair.verify()
    import row_assembly
    row_assembly.verify()
    import row37
    row37.verify()
    import column_products
    column_products.verify()
    import column_phases
    column_phases.verify()
    import residue
    residue.verify()
    import choices
    choices.verify()
    import four_swaps
    four_swaps.verify()
    shown=re.findall(r"\\texttt\{([0-9]{37})\}",paper_source('swaps.tex'))
    cert=four_swaps.read()
    targets=[]
    for i,x in cert['words']:
        k=cert['K'][i][0]
        y=[a+9*b for a,b in zip(k,four_swaps.D)]
        targets.extend([x,y])
    demand([four.entries(v)for v in shown]==targets,"printed four-switch examples")
    import skew
    skew.verify()
    import traces
    traces.verify()
    import rank_three
    rank_three.verify()
    import rank_even
    rank_even.verify()
    import circle
    circle.verify()
    import conics
    conics.verify()
    import split_characters
    split_characters.verify()
    import linear_trace
    linear_trace.verify()
    import circle_quadratics
    circle_quadratics.verify()
    import circle_lifts
    circle_lifts.verify()
    demand(proper.ordinary(inventory)==(292999458020289012418441392,
                                      292999444972785694895082480))
    coupled=census.verify(census.read(census.GRAPH),fam=census.GRAPH)
    demand(proper.twisted(coupled)==26825316290417094878439498240)
    import twisted_lifts
    twisted_lifts.verify()
    lift_check.verify()
    margins()
    witnesses()
    residuals.verify()
    import profile_quadratics
    profile_quadratics.verify()
    import rotation
    rotation.check()
    walks()
    import sign_trials
    sign_trials.verify()
    import reflect_search
    reflect_search.evidence()
    import rrr
    rrr.evidence()
    print("Recorded results and certificates verified. Full search coverage is NOT claimed.")


if __name__=='__main__':
    verify()
