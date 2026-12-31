"""Rebuild the offline ENWS figure from the constructive recognizer."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'checks'))
from witness import construct, require, verify

bits = '1110101111010'
log = []
rows = construct(bits,log)
require(verify(bits,rows), 'invalid physical ranks')
require([x['points'] for x in log]==[[3],[2],[0],[1],[4],[5]], 'figure sequence changed')


def diagram(name, title, desc, width, height, items):
    return (f'<svg viewBox="0 0 {width} {height}" role="img" '
            f'aria-labelledby="{name}-title {name}-desc"><title id="{name}-title">{title}</title>'
            f'<desc id="{name}-desc">{desc}</desc>\n'+'\n'.join(items)+'</svg>')


def grid():
    items=[]
    for c in range(5):
        x=10+58*c
        items.append(f'<text class="col" x="{x+29}" y="15">{c}</text>')
        items.append(f'<rect class="mark" data-col="{c}" x="{x+2}" y="26" width="54" height="112"/>')
        for r in (0,1):
            name = 'upper' if not r else 'lower'
            items.append(f'<text class="rank {name}" x="{x+29}" y="{60+58*r}">{rows[r][c]}</text>')
    items.append('<rect x="10" y="24" width="290" height="116" class="outline"/>')
    def crease(x,y,dx,dy,bit):
        kind = 'valley' if bit=='1' else 'mountain'
        items.append(f'<path class="{kind}" d="M{x} {y}l{dx} {dy}"/>')
    for c in range(5):
        crease(10+58*c,82,58,0,bits[min(2*c+1,8)])
        if c<4:
            crease(68+58*c,24,0,58,bits[2*c])
            crease(68+58*c,82,0,58,bits[9+c])
            items.append(f'<text class="word" x="{68+58*c}" y="162">{"ENWS"[c]}</text>')
    return diagram('enws-grid','The five columns of ENWS',
        'The top ranks are 4, 3, 5, 0, 9 and the bottom ranks are 1, 2, 6, 7, 8.',310,172,items)


def arches():
    events = {t['points'][0]:i for i,t in enumerate(log)}
    first = [min(events[c],events[c+1]) for c in range(5)]
    items=[]
    def x(i):
        return 17+38*i
    for k in range(10):
        items.append(f'<path class="guide" d="M{x(k)} 54V282"/>')
    for p,y in enumerate((54,172,278)):
        items.append(f'<path class="stem" d="M6 {y}H370"/>')
        pairs=[]
        if p==2:
            pairs=[(a,b,first[c],'seam') for c,(a,b) in enumerate(zip(*rows))]
        else:
            for r in (0,1):
                for c in range(p,4,2):
                    pairs.append((rows[r][c],rows[r][c+1],events[c+1],'lower' if r else 'upper'))
        for a,b,t,ink in pairs:
            i,j=sorted((a,b))
            u,v=x(i),x(j)
            h=12*(j-i)+5
            if p==0:
                h=10*(j-i)+5
            items.append(f'<path data-step="{t}" data-page="{p}" data-pair="{i}-{j}" '
                         f'class="arc {ink}" d="M{u} {y}C{u} {y-h} {v} {y-h} {v} {y}"/>')
        for r in (0,1):
            for c,z in enumerate(rows[r]):
                style = 'dot upper' if r==0 else 'dot lower'
                items.append(f'<circle cx="{x(z)}" cy="{y}" r="4.2" class="{style}" '
                             f'data-wall="{c}" data-placed="{first[c]}"/>')
        label = ['Even links','Odd links','Seam'][p]
        items.append(f'<text class="line-label" x="6" y="{y+21}">{label}</text>')
    for i in range(10):
        items.append(f'<text class="col" x="{x(i)}" y="322">{i}</text>')
    items.append('<text class="axis" x="188" y="345">Rank, from bottom to top</text>')
    return diagram('enws-pages','The three pages of the stack',
        'Each of the thirteen creases joins its two ranks without crossing any other arch on the same page.',
        376,354,items)


explanation = [
    ('Open at the west turn',
     'Start with column 3 around column 2. The two links at W join them. The gap between the columns has counter zero.'),
    ('Let the north ray pass',
     'Column 2 ends and column 1 takes its place. Column 3 stays outside. Its gap now has counter +1, so a place must remain accessible.'),
    ('Insert the first column',
     'The start of the centre line adds column 0 between 3 and 1. The +1 stays in the upper gap. The new gap between 0 and 1 starts at zero.'),
    ('Close at the east turn',
     'Columns 0 and 1 end together. Column 3 is now exposed below. Its gap can discard the +1 because it reaches the exterior.'),
    ('Pass the south ray',
     'Column 4 replaces column 3. This time there is no enclosing column, so there is no finite counter to update.'),
    ('Read the finished stack',
     'Column 4 ends. All ten squares keep their ranks. On each page, every pair of arches is either nested or disjoint.'),
]
for info, (title,body) in zip(log,explanation):
    info.update(title=title,body=body)

html=(root/'sweep.in').read_text()
for key,value in [('RECOGNIZE',(root/'recognize.js').read_text()),
                  ('TRY',(root/'try.js').read_text()),('GRID',grid()),('ARCHES',arches()),('DATA',json.dumps(log,separators=(',',':')))]:
    require(html.count('@'+key+'@')==1,key)
    html=html.replace('@'+key+'@',value)
out=root/'sweep.html'
if '--check' in sys.argv:
    require(out.read_text()==html,'rebuild the illustration')
else:
    out.write_text(html)
print('ENWS figure verified against the input and the computed sweep.')
