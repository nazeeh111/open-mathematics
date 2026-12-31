"""Generate the GitHub figure from the 61-bit reader. Output SVG on stdout."""
from collections import Counter
from pathlib import Path

from run_packets import read
from verify_61 import check, member, word


def draw():
    args = member(2)
    W,H,a,b,n = args
    reader = read(*args,word())
    tiles = [reader.tile(j) for j in range(n)]
    check(Counter((w,h) for _,_,w,h in tiles)=={(7,9):60,(9,7):240})
    cells = set()
    for x,y,w,h in tiles:
        check(0<=x<=W-w and 0<=y<=H-h)
        cells.update((i,j) for j in range(y,y+h) for i in range(x,x+w))
    gaps = [(x,y) for x in range(W) for y in range(H) if (x,y) not in cells]
    check(gaps==[(27,27),(54,55),(81,83),(108,111)])
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="566" viewBox="0 0 1080 566" role="img" aria-labelledby="packet-title packet-description">',
           '  <title id="packet-title">A 300-tile packing with four vacant unit squares</title>',
           '  <desc id="packet-description">A 136 by 139 pallet filled with rectangles in two orientations. Five diagonal groups of upright tiles meet at four single-cell gaps. At right the uppermost gap is shown at the center of a 29 by 29 detail.</desc>',
           '  <rect width="1080" height="566" fill="#f7f9f7"/>',
           '  <g font-family="Arial, Helvetica, sans-serif" text-anchor="middle" fill="#173745">']
    def text(x,y,label,size=24,color="#173745",weight=400):
        out.append(f'    <text x="{x:g}" y="{y:g}" font-size="{size}" font-weight="{weight}" fill="{color}">{label}</text>')
    def rect(x,y,w,h,col,edge="#173745",stroke=1):
        out.append(f'    <rect x="{x:g}" y="{y:g}" width="{w:g}" height="{h:g}" fill="{col}" stroke="{edge}" stroke-width="{stroke:g}"/>')
    def panel(left,top,k,X,Y,d,e,detail):
        labels = {}
        rect(left,top,k*d,k*e,"#fff","none",0)
        for x,y,w,h in tiles:
            u,v=max(X,x),max(Y,y)
            r,s=min(X+d,x+w),min(Y+e,y+h)
            if r<=u or s<=v:
                continue
            px,py=left+k*(u-X),top+k*(Y+e-s)
            rect(px,py,k*(r-u),k*(s-v),"#8bc6c9" if w==7 else "#f6dfae",
                 "#254959",1.6 if detail else 1)
            if detail and r-u==w and s-v==h:
                labels[x,y]=(px+k*w/2,py+k*h/2+7,w,h)
        for x,y in gaps:
            if X<=x<X+d and Y<=y<Y+e:
                px,py=left+k*(x-X),top+k*(Y+e-y-1)
                if detail:
                    rect(px,py,k,k,"#9b2b39","#9b2b39",.5)
                else:
                    out.append(f'    <circle cx="{px+k/2:g}" cy="{py+k/2:g}" r="5" fill="#9b2b39" stroke="#fff" stroke-width="1.5"/>')
        if detail:
            for key in ((99,111),(108,112)):
                cx,cy,w,h=labels[key]
                text(cx,cy,f"{w} × {h}",24,weight=600)
        rect(left,top,k*d,k*e,"none","#173745",2)
    text(265,48,"300 tiles",32,weight=700)
    text(815,48,"One of four gaps",32,weight=700)
    panel(61,80,3,0,0,136,139,False)
    panel(612,85,14,94,97,29,29,True)
    for color,stroke in (("white",6),("#923144",3)):
        rect(61+94*3,80+(139-126)*3,87,87,"none",color,stroke)
    out.extend(['    <path d="M483 284H592" fill="none" stroke="#55717c" stroke-width="2"/>',
                '    <path d="M580 276L594 284L580 292Z" fill="#55717c"/>'])
    text(265,539,"136 × 139 pallet",26)
    text(815,539,"29 × 29 detail",26)
    out.extend(["  </g>","</svg>"])
    return "\n".join(out)+"\n"


if __name__=="__main__":
    import sys
    if sys.argv[1:]==["--check"]:
        check(Path(__file__).with_name("packet-example.svg").read_bytes()==draw().encode())
        print("The drawing matches all 300 tiles, the four gaps and the magnified view.")
    elif sys.argv[1:]:
        raise SystemExit("usage: python3 -B packet_figure.py [--check]")
    else:
        sys.stdout.buffer.write(draw().encode())
