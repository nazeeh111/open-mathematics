"""Render GitHub illustrations from the actual honeycomb entries of the experiment."""
from pathlib import Path
import csv,json,subprocess,os
from math import sqrt,log10,cos,sin,pi
from reportlab.lib.colors import HexColor
from PIL import Image
import figures as f
from pdfcheck import conf
from figures import text,line,shape,dot,ink,sea,rust,gray,blue
def data():
    return json.loads(Path('Lab.html').read_text().split('application/json">')[1].split('</script>')[0])
def rect(x,y,w,h,col):
    f.c.setFillColor(HexColor(col));f.c.rect(x,y,w,h,stroke=0,fill=1)
def begin(name,w,h):
    f.folder=Path('tmp/pdfs');f.start(name,h,w)
    rect(0,0,w,h,'#FCFCF9')
def render(name):
    f.finish()
    target=Path('media');target.mkdir(exist_ok=True)
    subprocess.run(['pdftoppm','-singlefile','-png','-scale-to','1860',str(f.folder/(name+'.pdf')),str(target/name)],check=True)
    pic=Image.open(target/(name+'.png'))
    pic.thumbnail((1040,576),Image.Resampling.LANCZOS);pic.save(f.folder/(name+'-preview.png'))
def words():
    begin('eight-probes',1024,462)
    d=data();bit=d['sites']['8']
    law=d['words']['8']['0'];graph=d['grid']['8']['full']
    hit=lambda p:sum(1<<t for t in set(bit[i] for i in p) if t>=0)
    path=next(p for p in graph['paths'] if hit(p)==42)
    text(28,432,'ONE OF 256 PATTERNS',14,sea,True)
    text(28,401,'A walk visits regions 2, 4 and 6',23,ink,True)
    s=10.25
    def at(i):
        return 47+s*(1.5*(i//31)+(.25 if not i%2 else -.25)),95+(30-i%31)*s*sqrt(3)/2
    for i,b in enumerate(bit):
        if b>=0:
            x,y=at(i)
            shape([(x+s*1.035*cos((2*j+int(not i%2))*pi/3),y+s*1.035*sin((2*j+int(not i%2))*pi/3)) for j in range(3)],lw=0,fill='#87DABC' if (42>>b)&1 else '#E2E8EA',close=True)
    for i,b in enumerate(bit):
        for j in (([i+1] if i%31<30 else [])+([i+31] if i%2==0 and i//31<31 else [])):
            line(*at(i),*at(j),('#439583' if (42>>b)&1 else '#97ACB5') if b>=0 and b==bit[j] else '#BED2D2',.8)
    for j in range(8):
        xs=[at(i)[0] for i,t in enumerate(bit) if t==j]
        text(sum(xs)/len(xs),70 if j%2 else 374,str(j+1),16,sea if (42>>j)&1 else gray,True,'center')
    shape([at(i) for i in path],'#FFFFFF',7.5)
    shape([at(i) for i in path],'#00574F',4.6)
    for i,lab,off in [(path[0],'a',-16),(path[-1],'b',16)]:
        x,y=at(i);dot(x,y,6.4,ink,'#FFFFFF',1.3)
        text(x+off,y-5,lab,17,ink,True,'center')
    text(28,26,'Forecast',16,gray)
    text(113,25,f"{100*law['joint'][42]:.4f}%",23,sea,True)
    text(282,26,'Counted',16,gray)
    text(364,25,f"{100*law['probability'][42]:.4f}%",23,ink,True)
    line(572,24,572,438,'#CADADD',1.1)
    text(600,432,'ALL 256 PATTERNS',14,sea,True)
    text(600,401,'How close is the forecast?',23,ink,True)
    text(600,365,'Forecast probability',14.5,gray)
    X=lambda x:665+79*x
    Y=lambda y:112+58*y
    for j,t in enumerate(['0.001%', '0.01%', '0.1%', '1%', '10%']):
        line(X(0),Y(j),X(4),Y(j),'#CCD9DC',.9)
        line(X(j),Y(0),X(j),Y(4),'#DBE4E5',.8)
        text(X(0)-11,Y(j)-4,t,14,gray,align='right')
        text(X(j),Y(0)-21,t,14,gray,align='center')
    line(X(0),Y(0),X(4),Y(4),ink,.8)
    for ch,col,r in [('independent','#DD8455',2.35),('joint',sea,2.15)]:
        for x,y in zip(law['probability'],law[ch]):
            dot(X(log10(x)+5),Y(log10(y)+5),r,col)
    text(818,63,'Counted probability',14.5,gray,align='center')
    for offset,col,name in [(606,sea,'Magnet + walk'),(808,'#DD8455','Independent visits')]:
        dot(offset,30,4.6,col)
        text(offset+12,25,name,14.5,ink,True)
    render('eight-probes')
def reversal():
    begin('reversal',1024,428)
    text(28,398,'THE TWO-POINT TEST',14,sea,True)
    text(28,368,'A polymer doubles back',23,ink,True)
    f.colored_path(f.reversal(),10.3,51,58)
    text(28,20,'Count upward from each dot. A has one crossing, B has two.',15,gray)
    line(577,24,577,404,'#CADADD',1.15)
    text(604,398,'992 SITES   /   CENTERED ENDS',14,sea,True)
    text(604,368,'Chance of reversal',23,ink,True)
    t=next(r for r in f.rows('side_laws') if (r['k'],r['shift'],r['pair'],r['outcome'])==('8','0','primary','1'))
    for i,(value,col,lab) in enumerate([('independent',blue,'If independent'),('prediction',sea,'Walk prediction'),('polymer',rust,'Polymer count')]):
        y=297-84*i;v=float(t[value])
        text(607,y,lab,17,ink)
        text(991,y,f'{v*100:.4f}%',22,col,True,'right')
        rect(607,y-29,378,12,'#E7EFEE')
        rect(607,y-29,v*5600,12,col)
    line(605,68,988,68,'#CADADD',1.2)
    gap=100*abs(float(t['prediction'])-float(t['polymer']))
    text(607,30,'Absolute error',16,gray)
    text(989,30,f'{gap:.4f} points',20,sea,True,'right')
    render('reversal')

def seam_cover():
    from forty_eight import variance
    begin('sorted-seams',1024,438)
    h=4**12+1
    v=variance(h,0)
    target=sqrt(float(variance(h,24)/v))
    text(30,401,'SAME MAGNETIC COUPLINGS',14,sea,True)
    text(30,357,'Change the order of 48 seams',25,ink,True)
    text(30,323,'16,777,217 rows     /     24 strong + 24 weak seams in view',15,gray)
    for j in (0,1):
        y=247-110*j
        text(30,y+23,['Alternating','Strong, then weak'][j],17,ink,True)
        text(484,y+23,['1 ×',f'{target:,.2f} ×'][j],18,[gray,rust][j],True,'right')
        for k in range(48):
            X=34+k*9.46
            strong=k%2==0 if j==0 else k<24
            line(X,y-31,X,y+8 if strong else y-8,sea if strong else '#AF7C2B',6.6)
    line(30,71,484,71,'#CBDBD5',1)
    text(30,34,'Total correlation in both orders',17,gray)
    text(484,34,'√5',23,sea,True,'right')
    line(524,31,524,405,'#CBDBD5',1.2)
    text(559,401,'WIDTH RELATIVE TO ALTERNATING',14,sea,True)
    text(559,357,f'{target:,.2f} times as wide',25,ink,True)
    text(559,323,'Standard deviation on a logarithmic scale',15,gray)
    X=lambda j:631+j*7.25
    Y=lambda y:83+49*log10(y)
    for j in range(5):
        val=10**j
        line(X(0),Y(val),X(48),Y(val),'#D3DDD9',1.1)
        text(616,Y(val)-5,f'{val:,}×',13,gray,align='right')
    line(X(24),Y(1),X(24),Y(10000),gray,1.2,True)
    text(X(24)-11,251,'Threshold',14,gray,align='right')
    pts=[(X(2*j),Y(sqrt(float(variance(h,j)/v)))) for j in range(25)]
    shape(pts,rust,3.7)
    for j in range(0,25,6):
        dot(*pts[j],5.6,rust,'#FCFCF9',1.6)
        text(pts[j][0],57,2*j,15,ink,align='center')
    text(804,21,'Seams sorted in the central block',15,gray,align='center')
    render('sorted-seams')

def level_cover():
    from level_images import strip_example
    begin('strip-prediction',1080,443)
    text(32,404,'ONE POLYMER     /     TWO MEASUREMENTS',14,sea,True)
    strip_example(34,79,472)
    text(32,20,'A 32-row example. Green ticks mark single crossings.',16,gray)
    line(549,29,549,412,'#CDDCDB',1.5)
    src=[r for r in f.rows('level_scores') if r['height']=='128']
    r=src[0]
    text(584,395,'8,001 pairs. One blind test.',27,ink,True)
    text(584,361,'Among successful pairs, how often is there',16,gray)
    text(584,338,'one level in each outer quarter?',16,gray)
    for j,(k,title,col) in enumerate([('outer_forecast_lo','Magnet + walk',sea),('outer_polymer_lo','Polymer',rust)]):
        x=584+233*j
        text(x,293,title,16,col,True)
        text(x,249,format(100*float(r[k]),'.5f')+'%',32.5,col,True)
    line(584,226,1043,226,'#CDDCDB',1.15)
    text(584,195,'Largest error over any event',17.5,ink,True)
    for i,(r,t) in enumerate(zip(src,['Magnet + walk','Walk alone','Magnet alone','Two totals','Power law'],strict=True)):
        y=165-i*27
        col=sea if i==1 else rust if i==0 else '#708797'
        v=100*float(r['TV_hi'])
        text(584,y-5,t,14.5,ink,i<2)
        rect(729,y-4,222,10,'#E4ECEB')
        rect(729,y-4,222*v/1.6,10,col)
        text(1043,y-5,format(v,'.5f'),15,col,True,'right')
    text(584,19,'Percentage points    /    128 rows    /    smaller is better',14,gray)
    render('strip-prediction')

if __name__=='__main__':
    words()
    reversal()
    seam_cover()
    level_cover()
