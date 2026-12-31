"""Draw the same portion of one certified disk in all six foldings.

Run python3 -B illustrate.py > six-boxes.svg. The only inputs are the
grid cells, initial vertices and dimensions in six-6802-seeds.json.
The rectangles at left show the long faces at equal displayed length.
"""
from collections import defaultdict
import json
from math import sqrt
from pathlib import Path

import walk


def profile(short, long):
    height = 124*short/long
    return (f'<rect x="33" y="{47-height/2:.3f}" width="124" height="{height:.3f}" '
            'fill="#ededed" stroke="#191919" stroke-width="1.4"/>\n'
            f'<text x="95" y="105">1 × {short} × {long}</text>')


def panel(frame,dims):
    p,u,v = frame
    normal, = (j for j in range(3) if u[j]==v[j]==0)
    return normal,p[normal]//dims[normal]


def drawing(cells,frames,dims):
    """Use one orthogonal rotation for all six maps and one clipping window."""
    faces = {z:panel(f,dims) for z,f in frames.items()}
    # The long direction of the sheet is close to (9,8). Restrict the
    # drawing to the interval 401..460 along that axis, with a two-cell
    # margin so that clipping has no effect on the classification of edges.
    scale = 800/59
    k = scale/sqrt(145)
    tiles = sorted((x,y) for x,y in cells if 399*sqrt(145)<9*x+8*y<462*sqrt(145))
    fills,lines = defaultdict(list),defaultdict(list)
    for x,y in tiles:
        face,side = faces[x,y]
        shade = ('#fcfcfc','#bdbdbd')[side] if face==0 else '#292929'
        fills[shade].append(f'M{x} {y}h1v1h-1Z')
        for dx,dy,edge in [(1,0,f'M{x+1} {y}v1'), (0,1,f'M{x} {y+1}h1'),
                           (-1,0,f'M{x} {y}v1'), (0,-1,f'M{x} {y}h1')]:
            nb = x+dx,y+dy
            if nb not in cells:
                lines['rim'].append(edge)
            elif dx+dy>0:
                lines['fold' if faces[nb]!=faces[x,y] else 'flat'].append(edge)
    # SVG has a downward y-axis. Translate the drawing to the center
    # of its window after rotating it into the reading direction.
    out = ['<g clip-path="url(#crop)">',
           f'<g transform="matrix({9*k:.9f} {8*k:.9f} {8*k:.9f} {-9*k:.9f} '
           f'{193-401*scale:.6f} {65+1.70*scale:.6f})">']
    for color,squares in fills.items():
        out.append(f'<path fill="{color}" d="{"".join(squares)}"/>')
    for name,color,width in [('flat','#888888',.65),('fold','#111111',1.95),
                             ('rim','#111111',1.55)]:
        out.append(f'<path fill="none" stroke="{color}" stroke-width="{width/scale:.6f}" '
                   f'd="{"".join(lines[name])}"/>')
    out.append('</g></g>')
    return '\n'.join(out)


def figure():
    f = Path(__file__).parent/'certificates'/'six-6802-seeds.json'
    data = json.loads(f.read_text(encoding='ascii'))
    n,edges,targets = walk.check(data,1,6)
    if (n,edges,len(targets))!=(6802,10118,6):
        raise ValueError("wrong disk or list of boxes")
    part, = walk.planar(data['pieces'])
    rows = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1024 790" '
            'width="1024" height="790" role="img" aria-labelledby="title desc">',
            '<title id="title">One disk and six ways to fold it</title>',
            '<desc id="desc">Left, six rectangular faces at equal displayed length. '
            'Right, one window into the same 6802-square net. The outline stays fixed. '
            'Dark squares cover the four narrow sides in each folding.</desc>',
            '<defs><clipPath id="crop"><rect x="193" y="0" width="800" height="128"/>'
            '</clipPath></defs>',
            '<rect width="1024" height="790" fill="white"/>',
            '<g fill="#161616" font-size="26" font-family="Georgia,Times New Roman,serif" '
            'text-anchor="middle" stroke-linejoin="round" stroke-linecap="round">']
    for i,(dims,seeds) in enumerate(sorted(data['targets'],key=lambda z:sorted(z[0]))):
        frames = walk.propagate(part,seeds[0],dims,set())
        _,short,long = sorted(dims)
        rows.extend([f'<g transform="translate(0 {10+128*i})">',
                     profile(short,long), drawing(part[0],frames,dims),'</g>'])
    rows.append('</g></svg>')
    return '\n'.join(rows)+'\n'


if __name__=='__main__':
    print(figure(),end='')
