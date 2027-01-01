"""Vector figures made from measured data or the exact geometries in the text."""
from pathlib import Path
from math import sqrt,cos,sin,pi,hypot,exp,log,log10,acos,cosh,acosh
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth,registerFont
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
for name,file in [('Book','Vera.ttf'),('Heavy','VeraBd.ttf')]:
    registerFont(TTFont(name,str(Path(reportlab.__file__).parent/'fonts'/file)))
import csv,json
folder=Path("figures");folder.mkdir(exist_ok=True)
def rows(name):return list(csv.DictReader(open('results/'+name+'.csv')))
sea='#00685E';rust='#A44025';ink='#142840';blue='#426699';gray='#506478'
rule='#D5E0E3'; pale='#E5F0ED'; peach='#F8E5D8';gold='#AC752F'
light='#F5F8F8'
def start(name,h=164,w=464):
    global c,W,H
    H=h;W=w
    c=canvas.Canvas(str(folder/(name+'.pdf')),pagesize=(w,h),initialFontName="Book",invariant=True,pageCompression=1)
    c.setAuthor('Critical transport');c.setTitle(name.title())
    c.setLineCap(1);c.setLineJoin(1)
def finish():
    c.showPage();c.save()
def text(x,y,s,size=9,col=gray,bold=False,align='left',font=None):
    f=font or ('Heavy' if bold else 'Book')
    size*=.94;c.setFont(f,size);c.setFillColor(HexColor(col))
    width=stringWidth(str(s),f,size)
    left=x-width*({'center':.5,'left':0,'right':1}[align])
    assert left>=-2 and left+width<=W+2 and 0<=y<H,(s,left,y,width)
    c.drawString(left,y,str(s))
def line(x,y,X,Y,col=rule,lw=.65,dashed=False):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
    if dashed:c.setDash([3,3])
    c.line(x,y,X,Y)
    if dashed:c.setDash([])
def dot(x,y,r=2,col=sea,stroke=None,size=.6):
    c.setFillColor(HexColor(col))
    if stroke:c.setStrokeColor(HexColor(stroke));c.setLineWidth(size)
    c.circle(x,y,r,stroke=int(bool(stroke)),fill=1)
def shape(points,col=ink,lw=1,fill=None,close=False):
    p=c.beginPath();p.moveTo(*points[0])
    for x,y in points[1:]:p.lineTo(x,y)
    if close:p.close()
    if fill:c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
    c.drawPath(p,stroke=int(lw>0),fill=int(bool(fill)))
def key(x,y,name,col):
    line(x,y+3,x+11,y+3,col,1.75);text(x+15,y,name,8.2,ink)
def panel(x,y,w,h,xs,ys,xl=None,yl=None,xt=None,yt=None):
    X=xt or (lambda s:s);Y=yt or (lambda s:s)
    toX=lambda a:x+w*(X(a)-X(xs[0]))/(X(xs[-1])-X(xs[0]))
    toY=lambda b:y+h*(Y(b)-Y(ys[0]))/(Y(ys[-1])-Y(ys[0]))
    for i,u in enumerate(xs):
        line(toX(u),y-2,toX(u),y+1,gray)
        text(toX(u),y-12,(xl or xs)[i],8,gray,align='center')
    for i,v in enumerate(ys):
        line(x,toY(v),x+w,toY(v),rule,.55)
        text(x-5,toY(v)-2.6,(yl or ys)[i],8,gray,align='right')
    def series(coords,col=sea,lw=1.6,dots=True):
        pts=[(toX(a),toY(b)) for a,b in coords]
        if lw>0:shape(pts,col,lw)
        if dots:
            for a,b in pts:dot(a,b,2.15,col,'#FFFFFF',.55)
    return series,toX,toY
def front():
    start('front',164)
    data=json.loads(Path('Lab.html').read_text().split('application/json">')[1].split('</script>')[0])
    full=data['grid']['8']['full'];d=data['grid']['8']['L']
    nx=31;ny=32
    def at(i):
        return 16+5.18*(1.5*(i//nx)+(.25 if not i%2 else -.25)),17+(30-i%nx)*5.18*sqrt(3)/2
    def live(i):return i%nx>=d['cuts'][i//nx][0]
    for i in range(nx*ny):
        x,y=at(i)
        if not live(i):
            shape([(x+5.3*cos((2*j+int(not i%2))*pi/3),y+5.3*sin((2*j+int(not i%2))*pi/3)) for j in range(3)],lw=0,fill=peach,close=True)
    for i in range(nx*ny):
        for j in (([i+1] if i%nx<30 else [])+([i+nx] if i%2==0 and i//nx<31 else [])):
            line(*at(i),*at(j),'#99B7B2' if live(i) and live(j) else '#D6A98F',.37)
    path=next(p for p in full['paths'] if any(not live(i) for i in p))
    shape([at(i) for i in path],'#FFFFFF',2.8)
    for a,b in zip(path,path[1:]):
        line(*at(a),*at(b),sea if live(a) and live(b) else rust,1.75)
    for i,j,n in ((path[0],-8,'a'),(path[-1],8,'b')):
        x,y=at(i);dot(x,y,2.9,ink,'#FFFFFF');text(x+j,y-3,n,10,ink,True,'center')
    line(280,15,280,H-12)
    text(296,143,'A cut in a 992-site lattice',12,ink,True)
    text(296,126,'Probability of missing the cut',9,gray)
    for j,(v,t,col) in enumerate([('walk_pred','Walk',blue),('spin_pred','Magnet',rust),('mixed_pred','Joint',sea),('R0','Counted',ink)]):
        y=104-20*j
        text(296,y,t,10,col,True);text(457,y,f'{100*d[v]:.3f}%',11,col,True,'right')
        if j==2:line(296,y-7,457,y-7)
    text(296,24,'Joint error',9,gray);text(458,24,'0.244 points',10,ink,True,'right')
    text(8,2,'One path before deletion. Rust marks its intersection with the shaded sites.',8.5,gray)
    finish()
def collar():
    start('collar',144)
    V=[(-1,0),(1,0),(5,-4*sqrt(3)),(13,4*sqrt(3)),(-13,4*sqrt(3)),(-5,-4*sqrt(3))]
    xy=lambda x,y:(125+8.65*x,72+8.65*y)
    shape([xy(*p) for p in V],blue,1.3,light,True)
    shape([xy(*p) for p in [(-3,0),(3,0),(0,3*sqrt(3))]],sea,1.6,pale,True)
    for side in (-1,1):
        line(*xy(side,0),*xy(side*5,-4*sqrt(3)),rust,2.2)
        line(*xy(-side,4*sqrt(3)),*xy(7*side,-4*sqrt(3)),sea,.75,True)
    a,b=xy(-.55,0);x,y=xy(.55,0)
    line(a,b,x,y,ink,3);dot(*xy(0,0),2.8,ink,'#FFFFFF')
    text(125,58,'s',10,ink,True,'center')
    text(125,90,'T',10,sea,True,'center')
    text(62,111,'E',10,blue,True)
    text(265,122,'Extend a side past its corners',11,ink,True)
    text(265,103,'The two domains share a small flat',9)
    text(265,90,'patch around the source s. The old',9)
    text(265,77,'vertices of T are interior points of E.',9)
    key(265,55,'Larger domain',blue);key(362,55,'Inner triangle',sea)
    key(265,37,'Zero real coefficient',rust)
    text(265,13,'Dashed lines extend the two sloping sides.',8.6)
    finish()
def wall():
    start('wall',176)
    text(4,160,'Retreating one column',10.5,ink,True)
    S=8.4
    for j in range(3):
        x0=6+68*j
        def xy(x,y):return x0+sqrt(3)*S*x/2,38+S*(1.5*y+(-1)**(x+y)*.25)
        for x in range(7):
            for y in range(9):
                live=x>0 or j==0 or (j==1 and y%2)
                col=sea if x==0 and live else '#95ABA9'
                if x<6:line(*xy(x,y),*xy(x+1,y),col if live else '#E3D1C7',1 if live else .5,not live)
                if y<8 and (x+y)%2==0:line(*xy(x,y),*xy(x,y+1),col if x or not j else '#EFDED6',.9)
                dot(*xy(x,y),1.8 if x==0 else 1.25,(rust if j==1 and not x else col) if live else '#EACBBD')
        text(x0+22,19,['Full','Leaves','Cut'][j],9,ink,True,'center')
    line(205,14,205,162)
    text(220,160,'Share of walk cost from leaves',10.5,ink,True)
    Z=rows('wall_summary')
    v=[(int(r['k']),100*float(r['odd'])) for r in Z]
    high=int(max(y for _,y in v))+1
    ser,X,Y=panel(253,41,195,96,[2,4,8,16,32,64,128],[21,round((21+high)/2,1),high],xt=log)
    ser(v,sea);t=100/(3+sqrt(3))
    line(X(2),Y(t),X(128),Y(t),rust,1,True)
    text(X(14),Y(t)+31,'Limit 21.1325%',8.5,rust,True)
    text(350,11,'Mesh size k   /   logarithmic axis',8.5,gray,align='center')
    text(252,143,'Percent',8)
    finish()
def forecast():
    start('forecast',164)
    rr=rows('errors')
    for l,(fam,ttl) in enumerate([('A','Five primary shapes'),('B','Six new shapes')]):
        x=32+l*233
        text(x-24,148,ttl,11,ink,True)
        p,X,Y=panel(x,42,180,92,[2,3,4,5,6,7,8],[0,1,2,3,4,5])
        for j,col in [('walk_pred',blue),('spin_pred',rust),('mixed_pred',sea)]:
            vals=[(int(r['k']),float(r['max_abs'])*100) for r in rr if r['method']==j and r['family']==fam and r['k']!='all']
            p(vals,col)
    key(12,8,'Walk',blue);key(68,8,'Magnet',rust);key(134,8,'Joint',sea)
    text(457,8,'Maximum error in percentage points by mesh size k',8.4,gray,align='right')
    finish()
def pressure():
    start('gaussian',135)
    text(4,119,'Equal random signs at different loop parameters',11,ink,True)
    xs=[i/40 for i in range(161)]
    p,XX,YY=panel(38,28,222,74,[0,1,2,3,4],[0,.04,.08,.12],yl=['0','.04','.08','.12'])
    for k,col in zip([3.,3.5,4.],[rust,blue,sea]):
        theta=pi*(4/k-1)
        def pp(s):
            u=cos(theta)*cosh(s)
            return k*(theta**2+(acosh(u)**2 if u>1 else -acos(u)**2))/(8*pi**2)
        v=k*theta*cos(theta)/(4*pi**2*sin(theta)) if theta else 1/pi**2
        p([(s,pp(s)-v*s*s/2) for s in xs],col,lw=1.8,dots=False)
    text(150,3,'Real moment parameter s',8.4,gray,align='center')
    key(282,95,'3',rust);key(328,95,'3.5',blue);key(383,95,'4',sea)
    text(282,72,'Subtract the quadratic term from',9)
    text(282,59,'the log moment rate. Only at 4',9)
    text(282,46,'does the remainder vanish at',9)
    text(282,33,'every moment parameter s.',9)
    finish()
def strip():
    start('strip',181)
    Z=rows('discovery')
    text(6,162,'Locating the transition without its value',11.5,ink,True)
    text(8,142,'Absolute error in the first crossing',9.4,gray,True)
    text(244,142,'One-leg weight at the given coupling',9.4,gray,True)
    p,X,Y=panel(40,43,168,89,[6,7,8,9,10,11],[.00001,.0001,.001,.01,.1],yl=['.00001','.0001','.001','.01','.1'],yt=log10)
    p2,XX,YY=panel(273,43,178,89,[6,8,10,12,14],[.2,.3,.4,.5,.6,.7])
    for n,col in zip([0.,1.,2.],[sea,blue,rust]):
        x=1/sqrt(2+sqrt(2-n))
        v=[(int(r['large']),abs(float(r['x_est'])-x)) for r in Z if float(r['n'])==n and r['status']=='bracketed']
        p(v,col)
        v2=[(int(r['m']),float(r['h_difference'])) for r in rows('gaps') if int(r['legs'])==1 and float(r['n'])==n]
        p2(v2,col)
    key(6,9,'n = 0',sea);key(69,9,'n = 1',blue);key(132,9,'n = 2',rust)
    text(458,9,'Horizontal axis is strip size m, larger size for crossings.',8,gray,align='right')
    finish()
def angles():
    start('angle',172)
    Z=rows('tri_summary')
    Z=[r for r in Z if r['n']=='0.0' and int(r['m'])>=17 and int(r['cap']) in (96,128,192)]
    z={int(r['m']):r for r in sorted(Z,key=lambda r:int(r['cap']))}
    text(4,154,'A target near one quarter of a side',10.5,ink,True)
    text(236,154,'Tests of the winding identity',10.5,ink,True)
    xs=[17,33,65,97,129]
    p,X,Y=panel(32,43,178,92,xs,[.90,.925,.95,.975,1],yl=['.900','.925','.950','.975','1.00'])
    for k,col in [('observed',sea),('theory',rust)]:
        p([(m,float(r[k])) for m,r in sorted(z.items())],col)
    q,_,_=panel(265,43,180,92,xs,[.01,.03,.10,.30],yl=['.01','.03','.10','.30'],yt=log10)
    for k,col in [('linear',sea),('pole',blue)]:
        q([(m,float(r[k])) for m,r in sorted(z.items())],col)
    key(6,12,'Polymer estimate',sea);key(106,12,'Unshifted prediction',rust)
    key(243,12,'Linear',sea);key(301,12,'Pole',blue)
    text(457,12,'Side length m',8.3,gray,align='right')
    finish()
def sph():
    start('sphere',184)
    Z=[r for r in rows('sphere_scores') if r['a']=='0' and r['b']=='1']
    for i,d in enumerate((3,4,5)):
        x=25+155*i
        text(x-14,164,'Dimension '+str(d),10.6,ink,True)
        xs=[[8,16,32,64,128],[8,12,20,32,40],[6,8,12,16,24]][i]
        p,X,Y=panel(x,42,115,111,xs,[5,7,9,11],xt=log)
        for spec,col in zip('ACB',[sea,blue,rust]):
            vals=[(int(r['L']),float(r['z'])) for r in Z if r['rule']==spec and int(r['d'])==d]
            p(vals,col)
    key(8,9,'A',sea);key(47,9,'B',rust);key(87,9,'C',blue)
    text(455,9,'Scaled mass at a = 0, b = 1 by side L on a logarithmic axis',8.4,gray,align='right')
    finish()
def recursive():
    start('recursive',173)
    data=json.loads(Path('Lab.html').read_text().split('application/json">')[1].split('</script>')[0])['rec']
    t=data['4']
    pts=[(12+162*x,21+162*y) for x,y in t['loc']]
    N=len(pts)
    for x,y in t['edges']:line(*pts[x],*pts[y],('#C5A38E' if min(x,y)>=2*N//3 else '#A4B9B6'),.49)
    path=next(p for p in t['cases'][1]['paths'] if any(v>=2*N//3 for v in p))
    for a,b in zip(path,path[1:]):
        line(*pts[a],*pts[b],rust if max(a,b)>=2*N//3 else sea,1.24)
    for v in [path[0],path[-1]]:dot(*pts[v],2.7,ink,'#FFFFFF')
    text(93,4,'One uncut path on 729 sites',8.8,gray,align='center')
    text(203,155,'Probability of missing the upper third',11,ink,True)
    p,X,Y=panel(237,46,206,94,[1,2,3,4,5],[0,.25,.5,.75,1],xl=['27','81','243','729','2187'],yl=['0','25%','50%','75%','100%'])
    for j,col in enumerate([blue,sea,rust]):
        p([(i,data[str(i)]['cases'][j]['prob']) for i in range(1,6)],col)
        key(205+83*j,13,f"q = {data['5']['cases'][j]['q']:.4f}",col)
    finish()
def common():
    start('common',143)
    text(4,126,'What the common counts preserve',11,ink,True)
    for x,y,rx,ry,col in [(108,62,102,48,ink),(68,61,54,34,sea),(152,58,19,25,rust),(46,64,24,21,blue)]:
        c.setStrokeColor(HexColor(col));c.setLineWidth(1.4);c.ellipse(x-rx,y-ry,x+rx,y+ry)
    for x,y,i in [(35,62,'a'),(55,70,'b'),(92,63,'c'),(153,58,'d')]:
        dot(x,y,2,ink);text(x-2,y+5,i,8.5,ink,True)
    for j,(a,x) in enumerate([('a, b',3),('a, c',2),('c, d',1)]):
        y=100-31*j
        text(230,y,a,10,ink,True);line(262,y+3,360,y+3,rule,.6)
        for t in range(x):line(262+t*33,y+3,290+t*33,y+3,[ink,sea,blue][t],4)
        text(375,y,str(x)+' shared',9,gray)
    text(228,9,'A loop around d alone needs a second probe.',8.6,gray)
    finish()
def height():
    start('height',168)
    Z=rows('height_scores')
    pts=[r for r in Z if int(r['cap'])==(96 if int(r['k'])<=8 else 128)]
    text(3,150,'Variance of the flat average',11,ink,True)
    text(237,150,'Relative error in the fourth moment',11,ink,True)
    a,X,Y=panel(39,39,168,95,[4,8,16,32,64],[.08,.09,.1,.11,.12],yt=None,xt=log)
    for val,col in [('var0_walk',blue),('var0',sea)]:
        a([(int(r['k']),float(r[val])) for r in pts],col)
    b,_,_=panel(268,39,174,95,[4,8,16,32,64],[0,5,10,15],yl=['0','5%','10%','15%'],xt=log)
    for val,col in [('fourth0_rel',sea),('fourth1_rel',rust)]:
        b([(int(r['k']),100*float(r[val])) for r in pts],col)
    key(10,9,'Walk',blue);key(70,9,'Loop estimate',sea)
    key(247,9,'Flat',sea);key(302,9,'Sine',rust)
    text(458,9,'Mesh size k',8.4,gray,align='right')
    finish()
def outer():
    start('outer',175)
    x0=104; y0=88; h=24.2
    def pt(z):return x0+h*z.real,y0+h*z.imag
    text(4,159,'Four marks around a shared edge',10.5,ink,True)
    text(232,159,'Largest guaranteed edge weight',10.5,ink,True)
    line(218,15,218,164)
    u=.5j;v=-.5j
    def hexdet(p,q,s):
        return [p]+[p+sum((q-p)*complex(cos(j*pi/3),s*sin(j*pi/3)) for j in range(2,2-k,-1)) for k in range(1,6)]
    for s in (-1,1):
        arc=hexdet(u,v,s)
        shape([pt(z) for z in arc],sea,1.3,pale,True)
        for j in (1,3):
            child=hexdet(arc[j],arc[j+1],s)
            shape([pt(z) for z in child],blue,1.23,'#F1F4FA',True)
            for z in child:dot(*pt(z),1.3,blue)
            z=child[1 if j==1 else -2]
            X,Y=pt(z)
            dot(X,Y,3.2,ink,'#FFFFFF',.7)
            text(X,Y+(4.8 if j==1 else -11),('ad' if s==-1 else 'bc')[j//2],10,ink,True,'center')
        for z in arc:dot(*pt(z),1.45,sea)
    line(*pt(u),*pt(v),rust,2.5)
    for z,l in [(u,'u'),(v,'v')]:
        X,Y=pt(z);dot(X,Y,2.5,rust);text(X,Y+(5 if z==u else -12),l,9,rust,True,'center')
    text(104,5,'Four height-zero pieces flank the rung.',8.4,gray,align='center')
    T=json.loads(Path('results/sharp.json').read_text())['tests']
    for j,(k,t) in enumerate([('three','Three marks'),('two','Two marks'),('four','Crossing'),('deletion','Avoidance')]):
        y=132-30*j;x=float(T[k]['root'][0])
        text(232,y,t,9.1,ink,True)
        text(458,y,f'{x:.6f}',9.5,ink,False,'right')
        line(233,y-7,458,y-7,rule,1.3)
        X=233+(x-.64)/.08*225
        line(233,y-7,X,y-7,sea,2)
        dot(X,y-7,2.8,sea,'#FFFFFF')
    for x in (.64,.66,.68,.70,.72):
        X=233+(x-.64)/.08*225
        line(X,23,X,26,gray,.65)
        text(X,12,f'{x:.2f}',8,gray,align='center' if x<.72 else 'right')
    finish()

def ward():
    start('ward',144)
    text(6,131,'How many obstacles expose a false probability law?',11,ink,True)
    draw,X,Y=panel(42,33,267,76,[2,4,6,8,10,12,13],[.50,.55,.60,.625],yl=['.500','.550','.600','.625'])
    line(X(2),Y(.625),X(13),Y(.625),rust,1.4,True)
    B=[(int(r['n']),float(r['to_numerator'])/1e6) for r in rows('ward_bounds') if int(r['n'])>=5]
    P=[(2,.5),(3,(13+5*sqrt(5))/44),(4,.57886220172689)]
    draw(P,sea,1.5,True)
    draw(B,blue,0,True)
    for a,b in B:
        z=Y(b)
        line(X(a),z-1.8,X(a),z-7,blue,.8)
    text(173,5,'Number of boundary tests',8.7,gray,align='center')
    line(323,22,323,119)
    for i,(v,t,col) in enumerate([('5/8','All finite orders',rust),('0.578862…','Four tests, sharp',sea),('> 0.621973','Thirteen tests',blue)]):
        y=98-34*i
        text(337,y,v,12,col,True)
        text(337,y-12,t,8.5,gray)
    finish()

def words():
    start('words',174)
    text(5,159,'Eight observation regions',10.9,ink,True)
    text(237,159,'All 256 joint probabilities',10.9,ink,True)
    d=json.loads(Path('Lab.html').read_text().split('application/json">')[1].split('</script>')[0])
    bit=d['sites']['8'];r=d['words']['8']['0']
    nx=31;ny=32;z=4.15
    def at(i):return 15+z*(1.5*(i//nx)+(.25 if not i%2 else -.25)),31+(30-i%nx)*z*sqrt(3)/2
    for i,b in enumerate(bit):
        if b<0:continue
        x,y=at(i)
        shape([(x+z*1.03*cos((2*j+int(not i%2))*pi/3),y+z*1.03*sin((2*j+int(not i%2))*pi/3)) for j in range(3)],lw=0,fill='#91D6BF' if 42>>b&1 else '#DFE6EB',close=True)
    for i,b in enumerate(bit):
        for j in (([i+1] if i%nx<30 else [])+([i+nx] if i%2==0 and i//nx<31 else [])):
            line(*at(i),*at(j),('#3D9382' if 42>>b&1 else '#8E9FAF') if b>=0 and b==bit[j] else '#ABBFBD',.32)
    for j in range(8):
        X=[at(i)[0] for i,t in enumerate(bit) if t==j]
        text(sum(X)/len(X),19.6 if j%2 else 143.2,str(j+1),9,sea if 42>>j&1 else gray,True,'center')
    for i,t,s in [(15,'a',-8),(976,'b',8)]:
        x,y=at(i);dot(x,y,2.65,ink,'#FFFFFF');text(x+s,y-2.5,t,9,sea,True,'center')
    line(222,18,222,152)
    draw,X,Y=panel(266,48,175,90,[-5,-4,-3,-2,-1],[-5,-4,-3,-2,-1])
    for i in range(1,6):line(X(-5),Y(-i),X(-1),Y(-i),rule,.5)
    line(X(-5),Y(-5),X(-1),Y(-1),ink,.7)
    for name,col,size in [('independent','#CE8769',1.2),('joint',sea,1.1)]:
        for a,b in zip(r['probability'],r[name]):
            assert a>0 and b>0
            x,y=X(log10(a)),Y(log10(b))
            assert 220<x<460 and 9<y<150
            dot(x,y,size,col)
    text(267,143,'log10 forecast',8,gray)
    text(444,22,'log10 counted probability',8,gray,align='right')
    key(237,3.5,'Independent hits','#CE8769');key(348,3.5,'Joint prediction',sea)
    text(4,3.5,'Pattern 42 hits regions 2, 4 and 6 only.',8.5,gray)
    finish()

def ports():
    start('ports',155)
    text(6,141,'First crossings absorb a change of endpoint',11,ink,True)
    for y in (22,111):line(14,y,453,y,ink,1.1)
    for x in (77,145):
        c.setFillColor(HexColor(pale))
        c.rect(x-29,23,58,36,stroke=0,fill=1)
    line(14,60,453,60,gray,1,True)
    P=[(77,22),(76,36),(93,44),(103,41),(116,54),(124,60)]
    Q=[(145,22),(147,32),(133,45),(136,49),(124,60)]
    shape(P,blue,2);shape(Q,rust,2)
    path=[(124,60),(116,74),(128,86),(154,85),(170,75),(198,74),(212,90),(238,99),(270,95),(280,81),(312,80),(331,94),(354,93),(380,111)]
    shape(path,sea,2)
    for (x,y),color in ((P[0],blue),(Q[0],rust),(path[0],sea),(path[-1],sea)):dot(x,y,3,color,'#FFFFFF')
    text(77,9,'b',9,blue,True,'center');text(145,9,"b'",9,rust,True,'center');text(380,117,'a',9,sea,True,'center')
    text(115,64,'same landing',8,sea,True,'right')
    text(449,64,'renewal level',8,gray,align='right')
    text(243,37,'Two possible starts below the cut',9,ink)
    text(17,118,'The remainder has the same weight in both experiments.',9,gray)
    finish()

def onearc():
    start('onearc',146)
    def arc(x,y,r,a=0,b=pi):
        return [(x+r*cos(a+(b-a)*j/64),y+r*sin(a+(b-a)*j/64)) for j in range(65)]
    text(6,132,'Reveal the near piece',11,ink,True)
    text(240,132,'Test the far point',11,ink,True)
    for offset in [0,233]:
        u=105+offset
        shape(arc(u,22,47),rule,.7,light,True)
        shape(arc(u,22,21),'#B2D4CA',.7,pale,True)
        line(9+offset,22,218+offset,22,ink,.9)
        shape([(u-37.6,50.2),(u-32,44),(u-31,37),(u-21,35),(u-18,28),(u-6,25),(u+5,26),(u+7,29),(u+16,29),(u+24,39),(u+34,44),(u+37.6,50.2)],sea,2)
        for dx in [-37.6,37.6]:dot(u+dx,50.2,2.6,sea,'#FFFFFF')
        dot(u,32.5,2,rust);dot(u,94,2,rust)
        text(u+5,30,'w',9,rust,True);text(u+5,92,'z',9,rust,True)
        text(u+3,13,'0',7,ink)
    path=[(300.4,50.2),(292,54),(296,63),(280,77),(283,91),(299,91),(304,109),(329,115),(339,109),(354,117),(376,105),(379,90),(396,89),(402,71),(386,60),(375.6,50.2)]
    shape(path,blue,1.7)
    text(10,4,'The green arc fixes enclosure of w.',8.5,gray)
    text(244,4,'The blue completion decides enclosure of z.',8.5,gray)
    line(227,12,227,135)
    line(152,65,170,78);text(173,76,'outer cut',8,gray)
    line(94,41,53,68);text(12,71,'inner cut',8,gray)
    finish()

def reversal():
    return next(r['path'] for r in json.loads(Path('results/side_paths.json').read_text()) if (r['k'],r['shift'],r['pair'],r['code'])==(8,0,'primary',1))
def colored_path(p,z,x,y,paint=False):
    def at(i):return x+z*(1.5*(i//31)+(.25 if not i%2 else -.25)),y+(30-i%31)*z*sqrt(3)/2
    def face(m,n):return x+z*(1.5*(n+.5)),y+(30-m)*z*sqrt(3)/2
    if not paint:
        for i in range(31*32):
            for j in (([i+1] if i%31<30 else [])+([i+31] if i%2==0 and i//31<31 else [])):
                line(*at(i),*at(j),'#CAD6DA',.075*z)
        line(*face(15,15),*face(-1.5,15),gray,.13*z,True)
        line(*face(15,15),*face(31.5,15),gray,.13*z,True)
    else:
        for j in range(31):
            crossings=[a%31 for a,b in zip(p,p[1:]) if {a//31,b//31}=={j,j+1}]
            prev=None
            for i in range(1+j%2,30,2):
                X,Y=face(i,j)
                state=sum(t<i for t in crossings)%2
                if prev is not None and prev!=state:
                    line(X,Y,X,Y+z*sqrt(3),rust,.5*z)
                dot(X,Y,.48*z,sea if state else '#CADBDA')
                prev=state
    if not paint:
        shape([at(i) for i in p],'#FFFFFF',.65*z)
        shape([at(i) for i in p],sea,.405*z)
        for i,u,dir in [(p[0],'a',-1),(p[-1],'b',1)]:
            X,Y=at(i);dot(X,Y,.59*z,ink,'#FFFFFF',.13*z)
            text(X+1.42*z*dir,Y-.39*z,u,1.65*z,ink,True,'center')
        for i,m,offset,col in [(10,'A',1,rust),(20,'B',-1,blue)]:
            X,Y=face(i,15)
            dx,dy=offset*-2*z,offset*1.05*z
            line(X,Y,X+dx,Y+dy,'#FFFFFF',.4*z)
            line(X,Y,X+dx,Y+dy,col,.17*z)
            dot(X,Y,.46*z,col,'#FFFFFF',.1*z)
            dot(X+dx,Y+dy,z,col,'#FFFFFF',.12*z)
            text(X+dx,Y+dy-.45*z,m,1.32*z,'#FFFFFF',True,'center')
def sideclock():
    start('sideclock',163)
    p=reversal()
    text(6,149,'An actual lattice path',10.8,ink,True)
    text(240,149,'Only its two sides',10.8,ink,True)
    colored_path(p,4.22,17,26)
    colored_path(p,4.22,252,26,True)
    line(231,8,231,155)
    text(6,6,'A is on the right and B on the left.',9,gray)
    text(240,6,'Rust marks vertical pairs that disagree.',9,gray)
    finish()
def sideplot():
    start('two-points',162)
    t=[r for r in rows('side_laws') if r['k']=='8' and r['shift']=='0' and r['pair']=='primary']
    text(6,147,'A rare reversal on 992 sites',11,ink,True)
    colored_path(reversal(),4.26,16,25)
    text(5,5,'One crossing above A and two above B.',8.6,gray)
    line(231,11,231,151)
    text(240,147,'Chance of a reversal',11,ink,True)
    for i,(key,col,lab) in enumerate([('independent',blue,'Independent sides'),('prediction',sea,'Walk forecast'),('polymer',rust,'Polymer count')]):
        y=114-38*i
        v=float(t[1][key])
        text(241,y,lab,9.5,ink)
        text(456,y,f'{v*100:.4f}%',10,col,True,'right')
        line(242,y-10,456,y-10,light,5)
        line(242,y-10,242+v*2950,y-10,col,5)
    text(240,5,'No polymer input in either forecast.',8.6,gray)
    finish()
def boundary_profiles():
    start('rim',163)
    t=[json.loads(line) for line in Path('results/rim.jsonl').read_text().splitlines()]
    F=rows('rim_forecasts')
    text(6,148,'Boundary to bulk, k = 32',10.8,ink,True)
    text(249,148,'Relative error of shape',10.8,ink,True)
    draw,X,Y=panel(35,34,174,91,[.25,.375,.5,.625,.75],[0,2,4,6])
    error,U,V=panel(280,34,174,91,[.25,.375,.5,.625,.75],[-3,-2,-1,0,1,2,3])
    line(U(.25),V(0),U(.75),V(0),gray,.6,True)
    for n,col in [(0.,sea),(1.,rust),(2.,blue)]:
        values=next(r['values'] for r in t if r['cap']==128 and r['k']==32 and r['n']==n)
        c0=(values[30][0]+values[31][0])/2
        points=[(int(v['j'])/63,values[int(v['j'])-1][0]/c0,float(v['profile'])) for v in F if v['k']=='32' and float(v['n'])==n and 16<=int(v['j'])<=47]
        draw([(x,z) for x,y,z in points],col,1.05,False)
        for x,y,z in points[::3]:dot(X(x),Y(y),1.8,col,'#FFFFFF',.4)
        error([(x,100*(y/z-1)) for x,y,z in points],col,1.25,False)
    text(8,129,'relative to center',8,gray);text(260,129,'percent',8,gray)
    key(7,3,'n = 0',sea);key(76,3,'n = 1',rust);key(143,3,'n = 2',blue)
    text(244,3,'Horizontal axis is fraction across the seam.',8,gray)
    finish()

def flowplot():
    start('flow',162)
    v=rows('flow_scores')
    for i,u in enumerate([-1,0,1]):
        x=5+i*154
        label=['−1/4','0','1/4'][i]
        text(x+69,145,'u = '+label,10.5,ink,True,'center')
        X=lambda j:x+26+(j+1)*52
        Y=lambda val:36+91*(val-.2)/.82
        for height in (.2,.4,.6,.8,1.):
            line(x+25,Y(height),x+133,Y(height),rule,.55)
            text(x+21,Y(height)-2.5,f'{height:.1f}',7,gray,align='right')
        for j in [-1,0,1]:text(X(j),22,str(j),8,gray,align='center')
        for depth,m,col,r in [(256,3,rust,2.4),(1048576,6,blue,3.2),(1048576,3,sea,1.8)]:
            series=sorted([row for row in v if int(row['N'])==depth and int(row['arity'])==m and int(row['u4'])==u],key=lambda a:int(a['v']))
            get=lambda row,name:sum(int(row[name+'_'+c]) for c in ['lo','hi'])/(2*int(row['den']))
            pts=[(X(int(row['v'])),Y(get(row,'prediction'))) for row in series]
            if depth==256:shape(pts,ink,.9)
            for row in series:
                a=X(int(row['v']));b=Y(get(row,'scaled'))
                assert 31<b<138
                dot(a,b,r,col,'#FFFFFF',.45)
        if i<2:line(x+147,21,x+147,150,rule)
    key(4,4,'Limit',ink);key(65,4,'3 children, 256',rust)
    key(169,4,'3 children, 1,048,576',sea);key(306,4,'6 children, 1,048,576',blue)
    text(456,4,'axis v',8,gray,align='right')
    finish()

def gates():
    start('gates',144)
    text(5,130,'A trace with a hidden return',11,ink,True)
    text(241,130,'Two single-crossing tests',11,ink,True)
    line(231,8,231,133)
    for dx in (0,236):
        for y in (31,112):line(10+dx,y,216+dx,y,ink,.8)
        for x in (78,152):
            X=x+dx
            shape([(X-6,32),(X+6,32),(X+6,111),(X-6,111)],lw=0,fill=peach if dx==0 else pale,close=True)
            line(X,32,X,111,rust if dx==0 else sea,.8,True)
    curve=[(10,70),(32,65),(51,84),(67,88),(99,79),(120,86),(148,68),(166,63),(184,73),(188,81),(178,85),(161,74),(147,80),(121,98),(102,90),(63,102),(37,89),(26,75),(21,84),(33,95),(65,108),(102,96),(121,105),(146,88),(165,81),(178,93),(194,85),(201,71),(216,70)]
    shape(curve,rust,1.7)
    p=[(246,70),(265,57),(284,84),(303,87),(330,72),(348,82),(342,95),(359,99),(376,86),(371,75),(385,60),(406,56),(424,72),(439,65),(452,70)]
    shape(p,sea,2.3)
    for b in (314,388):
        for (x,y),(X,Y) in zip(p,p[1:]):
            if x<b<X: dot(b,y+(Y-y)*(b-x)/(X-x),3,ink,'#FFFFFF',.8)
    for x in (10,216,246,452):dot(x,70,2.5,ink,'#FFFFFF')
    text(8,10,'Each band is crossed three times.',8.5,gray)
    text(243,10,'The middle piece carries a known kernel.',8.5,gray)
    finish()
def bridgeplot():
    start('bridge',149)
    text(6,135,'Which displacement is typical?',11,ink,True)
    text(268,135,'Variance of the slope',10.4,ink,True)
    draw,X,Y=panel(29,38,207,81,[0,1,2,3,4,5],[0,.1,.2,.3,.4,.5])
    for j in [1,2,3,4,5]:line(X(0),Y(j*.1),X(5),Y(j*.1),rule,.5)
    v=[r for r in rows('bridge_slope') if float(r['x'])<=5]
    for tag,col in [('ordinary_tail',blue),('irreducible_tail',sea)]:
        draw([(float(t['x']),float(t[tag])) for t in v],col,1.35)
    for x,label,val,col in [(95,'Strip law',.689224,blue),(56,'Single gap',4.824567,sea)]:
        text(268,x+8,label,9,ink)
        text(451,x+8,f'{val:.6f}',10,col,True,'right')
        line(269,x,450,x,rule,4);line(269,x,269+val*37,x,col,4)
    text(272,24,'7 ×',18,sea,True)
    text(313,26,'exact variance ratio',9.5,ink)
    text(270,6,'Horizontal displacement divided by height.',8,gray)
    key(8,5,'Strip law',blue);key(74,5,'Single gap',sea)
    text(225,5,'P(slope > x)',8,gray,align='right')
    finish()

def layers():
    from forty_eight import variance
    h=4**12+1
    v=variance(h,0)
    start('layers',155)
    text(4,141,'Same seams, different order',11.5,ink,True)
    text(4,126,'Only the central 48 positions are shown.',8.5,gray)
    text(4,101,'Alternating',9,ink,True)
    text(207,101,'1 ×',9.5,blue,True,'right')
    text(4,57,'Strong, then weak',9,ink,True)
    text(207,57,'3,344.37 ×',9.5,rust,True,'right')
    for i in range(48):
        x=6+i*4.24
        for y,plus in [(78,i%2==0),(34,i<24)]:
            line(x,y,x,y+15 if plus else y+9,sea if plus else gold,2.85)
    key(5,7,'Strong seam',sea);key(99,7,'Weak seam',gold)
    line(225,8,225,146,rule,.65)
    text(245,141,'Width relative to alternating',11.5,ink,True)
    text(245,126,'Standard deviation on a logarithmic scale',8.5,gray)
    series,X,Y=panel(276,34,173,76,[0,12,24,36,48],[1,10,100,1000,10000],
        yl=['1×','10×','100×','1,000×','10,000×'],yt=log10)
    line(X(24),Y(1),X(24),Y(10000),gray,.65,True)
    pts=[(2*n,sqrt(float(variance(h,n)/v))) for n in range(25)]
    series(pts,rust,1.6,False)
    for j in [0,6,12,18,24]:dot(X(2*j),Y(pts[j][1]),2.65,rust,'#FFFFFF',.6)
    text(X(24)-5,102,'24 seams',8,gray,align='right')
    text(362,5,'Length of the reordered block',8.4,ink,align='center')
    finish()
def phases():
    start('layer-laws',141)
    text(3,127,'Three limits for the standardized displacement',11,ink,True)
    text(4,112,'Each curve has variance one.',8.5,gray)
    series,X,Y=panel(25,22,260,80,[-3,-2,-1,0,1,2,3],[0,.2,.4,.6,.8])
    data=[(blue,'Gaussian',lambda z:exp(-.5*z*z)/sqrt(2*pi)),
          (sea,'Hyperbolic secant',lambda z:.5/cosh(.5*pi*z)),
          (rust,'Laplace',lambda z:exp(-sqrt(2)*abs(z))/sqrt(2))]
    for i,(col,label,fn) in enumerate(data):
        series([(k/40,fn(k/40)) for k in range(-120,121)],col,1.4,False)
        key(306,97-34*i,label,col)
        text(306,86-34*i,('Drift towards the exit','Balanced homogeneous layers','Drift away from the exit')[i],8,gray)
    finish()

def renewal():
    from fractions import Fraction
    start('renewal',155)
    t=rows('strip_bounds')
    text(4,140,'At a fixed height',11.5,ink,True)
    text(4,126,'Single-piece variance / bridge variance',8.6,gray)
    plot,X,Y=panel(22,31,188,81,[1,4,8,12,16],[1,3,5,7])
    pts=[(int(a['rows']),float(a['V2_lo'])/float(a['U2_hi'])) for a in t]
    line(X(1),Y(7),X(16),Y(7),rust,1,True)
    plot(pts,sea,1.55,True)
    text(113,3,'Height in rows',8.3,gray,align='center')
    line(230,4,230,145,rule,.65)
    text(248,140,'With a height discount',11.5,ink,True)
    text(248,126,'Same ratio bounded from height data alone',8.5,gray)
    draw,X1,Y1=panel(267,31,184,81,[0,.2,.4,.6,.8],[1,2,3,4,5])
    q=[(float(Fraction(r['discount'])),float(r['ratio_lo']),float(r['ratio_hi'])) for r in rows('renewal') if r['heights']=='16']
    for x,y,z in q:
        line(X1(x),Y1(y),X1(x),Y1(z),blue,2.25)
        for y0 in (y,z):line(X1(x)-3.1,Y1(y0),X1(x)+3.1,Y1(y0),blue,1.05)
        if z-y<.07:dot(X1(x),Y1((y+z)/2),2.6,blue)
    text(357,3,'Discount per row',8.3,gray,align='center')
    finish()

if __name__=='__main__':
    for f in (front,collar,wall,forecast,pressure,strip,angles,sph,recursive,common,height,outer,ward,words,ports,onearc,sideclock,sideplot,boundary_profiles,flowplot,gates,bridgeplot,layers,phases,renewal):
        f();print(f.__name__)
