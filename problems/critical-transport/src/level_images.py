"""Scale drawings from a verified path, the exact level law and the archived trials."""
from pathlib import Path
import json,math
import figures as f
from figures import line,shape,dot,text,ink,gray,gold,blue,sea,rule,rust,peach,pale,rows,panel
from reportlab.lib.colors import HexColor
from math import sqrt,log,log10
def rect(x,y,w,h,c):
    f.c.setFillColor(HexColor(c));f.c.rect(x,y,w,h,stroke=0,fill=1)

def example():
    data=json.loads(Path('Lab.html').read_text().split('application/json">')[1].split('</script>')[0])
    p=data['grid']['8']['full']['paths'][21]
    assert len(set(p))==len(p) and p[0]==15 and p[-1]==31*31+15
    cells=[[] for _ in range(33)]
    for u,v in zip(p,p[1:]):
        i,j=sorted([u,v])
        assert j-i==1 and j//31==i//31 or j-i==31 and i%2==0
        if j-i==31:cells[j//31].append(i%31)
    assert all(len(q)%2==1 for q in cells[1:-1])
    assert len(cells[18])==3 and len(cells[20])==5 and len(cells[22])==1
    return p,cells

def strip_example(x,y,w):
    # View across the page with height increasing to the right.
    p,cells=example()
    scale=w/48
    def at(i):return x+scale*(.75+1.5*(i//31)+(.25 if i%2==0 else -.25)),y+scale*(30-i%31)*sqrt(3)/2
    def cut(j):return x+1.5*j*scale
    h=15*sqrt(3)*scale
    rect(x,y,w,h,'#F2F7F7')
    rect(cut(16),y,cut(22)-cut(16),h,'#FBEDDB')
    for i in range(31*32):
        if i%31<30:line(*at(i),*at(i+1),'#BFCFD3',.081*scale)
        if i%2==0 and i//31<31:line(*at(i),*at(i+31),'#BFCFD3',.081*scale)
    for j in [0,32]:line(cut(j),y,cut(j),y+h,ink,.18*scale)
    for j in [16,20,22]:
        line(cut(j),y,cut(j),y+h,rust if j==20 else sea,.17*scale)
    shape([at(i) for i in p],'#FFFFFF',.68*scale)
    shape([at(i) for i in p],ink,.39*scale)
    for j in [16,20,22]:
        for k in cells[j]:
            dot(cut(j),y+scale*(30-k)*sqrt(3)/2,.39*scale,rust if j==20 else sea,'#FFFFFF',.12*scale)
    for j,i in [(0,p[0]),(32,p[-1])]:
        z,b=at(i)
        line(z,b,cut(j),b,ink,.39*scale)
        dot(cut(j),b,.45*scale,ink,'#FFFFFF',.12*scale)
    for j,a in enumerate(cells):
        if j in (0,32) or len(a)==1:
            line(cut(j),y-1.43*scale,cut(j),y-.42*scale,sea,.25*scale)
    for j in [0,16,22,32]:
        text(cut(j),y-3.25*scale,str(j),1.55*scale,sea,True,'center')
    line(cut(16),y+.5*scale+h,cut(22),y+.5*scale+h,gold,.2*scale)
    for j in (16,22):
        line(cut(j),y+.18*scale+h,cut(j),y+.8*scale+h,gold,.2*scale)
    text(cut(19),y+1.15*scale+h,'One piece',1.72*scale,rust,True,'center')

def levels():
    f.start('levels',183)
    strip_example(8,24,251)
    x=280
    text(x,159,'Read height from left to right',11.45,ink,True)
    text(x,141,'Each tick marks a level crossed once.',8.9,gray)
    text(x,127,'The shaded piece runs from 16 to 22.',8.9,gray)
    for y,j,n,col in [(101,16,1,sea),(85,20,5,rust),(69,22,1,sea)]:
        text(x,y,'Level '+str(j),9,ink)
        for i in range(n):dot(x+56+i*8,y+3,2.35,col)
        text(x+104,y,str(n)+(' crossing' if n==1 else ' crossings'),9,col,True)
    line(x,53,460,53,rule,.65)
    text(x,35,'Two random heights in one piece',9.15,ink,True)
    text(x,16,'Limiting probability',9,gray)
    text(449,12,'1 / 7',18,sea,True,'right')
    f.finish()

def neighbor_diagram():
    f.start('neighbor',157)
    text(4,139,'How one return becomes two crossings',11.5,ink,True)
    text(4,124,'Mark one interval in the outermost row. Each of its ends gives a move, and so does every interior lower site.',8.35,gray)
    for i in range(4):
        x=7+116*i
        if i:line(x-9,6,x-9,113,rule,.6)
        def pt(j):return x+9.9*j,83+11.4*(j%2)
        for j in range(10):line(*pt(j),*pt(j+1),rule,.72)
        for j in [2,8]:line(*pt(j),pt(j)[0],50,ink,1.9)
        for j in range(2,8):
            missing=(i==1 and j==2 or i==2 and j==7 or i==3 and j in (3,4))
            line(*pt(j),*pt(j+1),rust if missing else ink,1.3 if missing else 1.95,missing)
        if i==1:line(*pt(1),*pt(2),sea,2.2)
        if i==2:line(*pt(8),*pt(9),sea,2.2)
        for j in range(11):dot(*pt(j),1.75,ink if 2<=j<=8 and (i,j)!=(3,4) else '#AABDC4')
        for j in ([],[1,3],[7,9],[3,5])[i]:
            z,q=pt(j);line(z,q,z,q+12,sea,1.75)
            dot(z,q,2.5,sea)
        for j in [2,8]:dot(pt(j)[0],50,1.6,ink)
        text(x+49,29,('Original interval','Both turn right','Both turn left','Turn apart')[i],9.6,ink,True,'center')
        text(x+49,12,('Length 3','Add one site','Add one site','Delete one site')[i],8.55,gray,False,'center')
    f.finish()

def arch_convergence():
    f.start('amplitudes',159)
    a=rows('arch_scores')
    text(4,143,'A constant predicted before counting',10.85,ink,True)
    text(4,128,'Relative miss, percent  /  regular lattice',8.7,gray)
    plot,X,Y=panel(22,31,192,80,[8,16,32,64,128,256],[0,2,5,10,14],xt=log)
    for key,c in [('raw_relative_error_hi',rust),('difference_relative_error_hi',sea)]:
        plot([(int(v['rows']),100*float(v[key])) for v in a if int(v['rows']) in (8,16,32,64,128,256)],c,1.6)
    for x,t,k in [(103,'Raw ratios',rust),(103,'Differences',sea)]:
        y=100 if k==rust else 87
        line(x,y+3,x+15,y+3,k,1.5);dot(x+7.5,y+3,2,k)
        text(x+21,y,t,8.7,k,True)
    line(232,5,232,146,rule,.65)
    text(246,143,'Does the angle survive?',10.85,ink,True)
    text(246,128,'Crossing mass at 64 rows',8.7,gray)
    b={r['case']:r for r in rows('angle_scores') if r['rows']=='64'}
    obs={r['case']:r for r in rows('angle_mass') if r['rows']=='64'}
    for j,(k,angles) in enumerate([('square',[90]*4),('mixed',[60,75,90,105])]):
        x=246;y=83-46*j
        u=0.;v=0.
        for i,phi in enumerate(angles):
            z=math.radians(phi);dx=9*math.cos(z);dy=9*math.sin(z)
            for l in range(4):
                h=x+u+l*9
                shape([(h,y+v),(h+9,y+v),(h+9+dx,y+v+dy),(h+dx,y+v+dy)],sea,.63,pale if i%2 else '#F4F9F7',True)
            u+=dx;v+=dy
        text(304,y+22,k.title(),9.5,ink,True)
        text(304,y+9,'Predicted',8.5,gray);text(304,y-2,'Computed',8.5,gray)
        text(400,y+9,format(float(b[k]['B_forecast_lo']),'.6f'),8.75,ink,True,'right')
        text(400,y-2,format(float(obs[k]['B_lo']),'.6f'),8.75,sea,True,'right')
        text(460,y+6,format(100*float(b[k]['B_error_lo']),'-.3f')+'%',9.4,rust,True,'right')
    text(118,3,'Number of rows',8.3,gray,align='center')
    text(246,3,'One coefficient for both physical heights.',8.4,gray)
    f.finish()

def scores():
    f.start('levelscore',167)
    data=rows('level_scores')
    text(3,150,'All events made from successful pairs',11.4,ink,True)
    text(3,136,'Largest absolute probability error, in percentage points',8.8,gray)
    text(264,150,'Two heights in the same piece',11.4,ink,True)
    text(264,136,'Probability, percent',8.8,gray)
    line(249,2,249,158,rule,.75)
    trials=[z for z in data if z['height']=='128']
    for i,(r,name) in enumerate(zip(trials,['Magnet + walk','Walk only','Magnet only','Two totals','Power law'],strict=True)):
        y=110-i*20
        q=100*float(r['TV_hi']);col=sea if i==1 else rust if i==0 else blue
        text(4,y-2,name,8.65,ink,i<2)
        rect(83,y-2,107,6,'#E5ECEF');rect(83,y-2,107*q/1.6,6,col)
        text(238,y-2,format(q,'.5f'),8.7,col,True,'right')
    text(4,5,'128 rows     /     8,001 pairs     /     smaller is better',8.2,gray)
    plot,X,Y=panel(282,31,172,87,[8,32,64,96,128],[13,15,18,21,23])
    line(X(8),Y(100/7),X(128),Y(100/7),rust,1,True)
    pts=[(int(z['rows']),100*float(z['two_lo'])) for z in rows('level_gaps') if int(z['rows'])>=8]
    plot(pts,sea,1.75,False)
    for n,t in pts:
        if n in [8,16,32,64,128]:dot(X(n),Y(t),2.2,sea,'#ffffff',.6)
    text(386,55,'Limit  1/7',8.35,rust,True)
    text(370,4,'Rows in the strip',8.3,gray,False,'center')
    f.finish()

def memory():
    f.start('harmonics',165)
    text(4,148,'Four strips of equal physical height',11.3,ink,True)
    text(4,133,'Each drawing shows one repeating pair of rows.',8.55,gray)
    for i,j in enumerate([0,2,3,4]):
        x=7+60*i;y=63;u=0.;v=0.
        for h in (68-j,68+j):
            dy=17*sqrt(3)*h/128;dx=sqrt(17**2-dy**2)
            for k in range(2):
                z=x+u+17*k
                shape([(z,y+v),(z+17,y+v),(z+17+dx,y+v+dy),(z+dx,y+v+dy)],sea,.8,'#D7EDE8' if v else '#B4DCD4',True)
            u+=dx;v+=dy
        text(x+24,45,'j = '+str(j),9,ink,True,'center')
    for h in [63,63+2*17*sqrt(3)*68/128]:line(3,h,237,h,gray,.55,True)
    text(4,17,'Equal height cancels the leading response.',8.75,ink)
    line(243,3,243,154,rule,.7)
    text(258,148,'Predicting a small difference',11.25,ink,True)
    text(258,133,'Relative error in the difference at 64 rows',8.5,gray)
    stats={z['trial']:z for z in rows('harmonic_scores') if z['observable']=='B' and z['rows']=='64'}
    for j,(k,name,cc) in enumerate([('fifth','Fifth harmonic',blue),('fifth_seventh','Fifth and seventh',sea)]):
        r=stats[k];q=abs(float(r['relative_error_lo']))
        y=104-42*j
        text(258,y,name,9.05,cc,True);text(458,y,format(q,'.3g'),9,ink,True,'right')
        rect(259,y-15,198,7,'#E8EDF0')
        rect(259,y-15,-198*log10(q)/12,7,cc)
    for v in [0,3,6,9,12]:
        x=259+v*198/12
        line(x,43,x,46,gray,.55)
        text(x,32,v,8,gray,align='center')
    text(357,13,'Decimal accuracy  (−log10 error)',8.3,gray,False,'center')
    f.finish()

def clusters():
    f.start('shared',158)
    a=[r for r in rows('replicas') if r['copies']=='4']
    text(4,143,'Four polymers across one strip',11.5,ink,True)
    text(4,128,'Chance of a shared cut in the middle half',8.75,gray)
    plot,X,Y=panel(34,29,174,81,[16,32,64,128],[40,50,60,70],yl=['40%','50%','60%','70%'],xt=log)
    plot([(int(z['rows']),float(z['hit_lo'])*100) for z in a],rust,1.75)
    text(86,5,'Rows in the strip',8.2,gray)
    line(230,4,230,151,rule,.6)
    text(246,143,'Less frequent, more clustered',11.5,ink,True)
    text(246,128,'Mean shared cuts in the middle half',8.75,gray)
    plot,X,Y=panel(265,29,186,81,[16,32,64,128],[1.5,2.5,3.5,4.5],xt=log)
    plot([(int(z['rows']),float(z['conditional_lo'])) for z in a],sea,1.75)
    plot([(int(z['rows']),float(z['middle_lo'])) for z in a],blue,1.75)
    text(267,100,'Given a hit',8.5,sea,True)
    text(332,47,'All trials',8.5,blue,True)
    text(320,5,'Rows in the strip',8.2,gray)
    f.finish()

if __name__=='__main__':
    levels();neighbor_diagram();arch_convergence();scores();memory();clusters()
