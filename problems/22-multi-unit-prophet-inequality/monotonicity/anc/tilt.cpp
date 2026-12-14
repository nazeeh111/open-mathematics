// Uniform lower bound for the scaled loss. Integers in units of 2^(-46).
#include "exact.hpp"
using namespace fixed;
using std::min;
using std::max;

namespace {
constexpr int T=256;
I values[32*T+1];
I upperFunction(I x){
    // Chord interpolation for exp(-x).
    need(x>=0,"negative");
    if(x>=32*S)return values[32*T];
    int j=int(x/(S/T));
    I r=x%(S/T);
    return values[j+1]+up(values[j]-values[j+1],S-r*T);
}
I small(I d,I D,I e,I E,I x){
    // x is a lower bound for the rate in this sum.
    I c0=dn(d,e);
    I A=c0+squareDn(c0)/2+cubeDn(c0)/3;
    I B=x-E-(D+1)/2+dn(d+2*e,squareDn(d))/12;
    I C=S/2-ceilq(up(D+2*E,D),4)-ceilq(squareUp(E),2);
    I F=(squareDn(d)+3*dn(d,e)+3*squareDn(e))/12;
    I G=dn(d+2*e,S-squareUp(D)-up(D,E)-squareUp(E))/6;
    // Coefficients may be lowered individually, omitting a positive term in C.
    if(B<S||C<lo(35,100)||G<0)return 3*S;
    need(squareDn(B)>=2*C&&4*dn(B,C)>=6*G
        &&4*squareDn(C)+6*dn(B,G)>=12*F,"convexity");
    I r=up(E,D+E);
    I tail=ceilq(high(up(squareUp(E),cubeUp(r)),S-r),2);
    I factor=expAbove(A-tail);
    constexpr int J=64;
    I total=S/2;
    for(int i=1;i<=5*J;i++){
        I t=i*(S/J);
        I v=dn(t,B+dn(t,C+dn(t,G+dn(t,F))));
        total+=upperFunction(v);
    }
    I value=ceilq(total,J)+hi(2,1000000)-d/2+ceilq(up(squareUp(D),B),8);
    return up(factor,value);
}
I series(I d,I D,I e,I E,I rate,bool forced){
    // Input rate for a forced suffix is a lower bound for (1-exp(-h*y))/h.
    if(d<=S/32){
        I x=rate;
        if(forced){
            I term=rate;
            for(int i=2;i<=8;i++){term=dn(term,dn(d,rate));x+=term/i;}
        }
        return small(d,D,e,E,x);
    }
    I p=forced?S-dn(d,rate):expAbove(dn(d,rate));
    I w=up(D,p),total=0;
    I step=dn(d,d+e),off=up(D,E);
    for(int i=1;i<=1040;i++){
        total+=w;
        I num=S-i*step;
        if(num<=0)return total;
        I den=S-(i+1)*off;
        if(den<=0||num>2*den||w>=S||total>=2*S)return 3*S;
        w=ceilq(W(up(w,p))*num,den);
    }
    need(false,"truncation");
    return total;
}
I target(I d,I e,I E){
    return hi(1525,10000)+ceilq(W(E)*1175,10000)
             -15*squareDn(e)/1000-dn(d,e)/10-103*squareDn(d)/1000;
}
#include "rare.hpp"
I ratio(I h,I y){
    // Integral from 0 to y of exp(-hs), by an odd Taylor lower bound.
    I t=up(h,y);
    need(t<3*S,"exprel");
    I v=S;
    for(int j=20;j>=2;j--){
        v=(j%2==0)?S-ceilq(up(t,v),j):S-dn(t,v)/j;
        if(v<=0)return 0;
    }
    return dn(y,v);
}
bool prove(I d,I D,I e,I E){
    I H=D+E;
    I x=lo(27,10)+e/2-ceilq(3*D,10), y=lo(27,10)-squareUp(E)-ceilq(65*D,100);
    I X=hi(27,10)+ceilq(E,2)-3*d/10, Y=hi(27,10)-squareDn(e)-65*d/100;
    I A=(squareDn(d)+dn(d,e)+squareDn(e))/12
         -ceilq(up(cubeUp(H),cubeUp(D)+cubeUp(E)),120);
    // - H_entropy - (x+y-e H_entropy) c + A.
    I c=target(d,e,E);
    I B=S/2-A;
    I z=B+up(X+Y-dn(e,B),c)-A;
    I rhs=dn(S-up(D,E),expBelow(z));
    I lhs=up(hi(398943,1000000),series(d,D,e,E,x,false)+series(e,E,d,D,ratio(H,y),true));
    return lhs<rhs;
}
I leaves=0,excluded=0,maxDepth=0;
bool possible(I a,I b,int m){
    return a==0||(S/a>=m&&S/a>=ceilq(S,b));
}
void visit(I d,I e,I step,int depth){
    I D=d+step,E=e+step,H=D+E,h=d+e;
    if(!possible(dn(h,d),up(H,D),6)||!possible(dn(h,e),up(H,E),5)){
        ++excluded;return;
    }
    if(depth>=5&&prove(d,D,e,E)){
        ++leaves;maxDepth=max<I>(maxDepth,depth);return;
    }
    if(depth==22){
        std::cerr<<"unresolved "<<show(d)<<" "<<show(e)<<"\n";
        need(false,"stop");
    }
    step/=2;
    for(int x=0;x<2;x++)for(int y=0;y<2;y++)visit(d+x*step,e+y*step,step,depth+1);
}
}
int main(){
   for(int j=0;j<=32*T;j++)values[j]=expAbove(j*(S/T));
   for(int l=1;l<=4;l++)rareVisit(l,true,0,hi(1,l+2),0);
   for(int l=2;l<=5;l++)rareVisit(l,false,0,hi(1,l+5),0);
   std::cout<<"Verified "<<endpoints<<" rare intervals and excluded "<<missing<<" empty intervals"<<std::endl;
   visit(0,0,S/2,1);
   std::cout<<"Verified loss polynomial on "<<leaves<<" boxes and excluded "
            <<excluded<<" empty boxes, maximum accepted depth "<<maxDepth<<"\n";
}
