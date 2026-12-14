// Alternative scaled-loss verification for k>=5 and M>=6.
// Independent subdivision in a lattice with denominator 2^52.
// Discount bounds are from Taylor polynomials, and the direct sum uses
// the ratio as 1 plus a signed increment.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <cstdint>
using namespace std;
using I=int64_t;
using W=__int128;
constexpr I Q=I(1)<<52;
constexpr int resolution=512;

void check(bool b){if(!b)throw runtime_error("enclosure");}
I upper(W n,W d){
   check(d>0);W r=n>=0?(n+d-1)/d:n/d;
   check(-W(1LL<<62)<r&&r<W(1LL<<62));
   return I(r);
}
I lower(W n,W d){return -upper(-n,d);}
I hi(I a,I b){return upper(W(a)*b,Q);}
I lo(I a,I b){return lower(W(a)*b,Q);}
I square(I x){return hi(x,x);}
I cube(I x){return hi(x,square(x));}
I hf(int n,int d){return upper(W(Q)*n,d);}
I lf(int n,int d){return lower(W(Q)*n,d);}
I expMinus(I u,bool high){
    // Evaluate exp(-u) by the reciprocal of exp(u/64)^64.
    check(0<=u&&u<=32*Q);
    I loX=u/64,hiX=upper(u,64);
    I floorSum=Q,ceilSum=2*Q;
    for(int i=18;i>=1;i--){
        floorSum=Q+lo(floorSum,loX)/i;
        ceilSum=Q+upper(hi(ceilSum,hiX),i);
    }
    I v=high?upper(W(Q)*Q,floorSum):lower(W(Q)*Q,ceilSum);
    for(int i=0;i<6;i++)v=high?square(v):lo(v,v);
    return v;
}
array<I,32*resolution+1> values;
I expAt(I t){
    check(t>=0);
    if(t>=32*Q)return values.back();
    I step=Q/resolution,i=t/step,r=t%step;
    return upper(W(step-r)*values[i]+W(r)*values[i+1],step);
}
I integrated(I q,I u,I p,I v,I rate){
    I pq=lo(p,q),pp=lo(p,p),qq=lo(q,q);
    I a=pq+lo(pq,pq)/2+lo(pq,lo(pq,pq))/3;
    I b=rate-v-upper(u,2)+lo(q+2*p,qq)/12;
    I f=(qq+3*pq+3*pp)/12;
    I c=Q/2-upper(hi(u+2*v,u),4)-upper(square(v),2)+lo(qq,f);
    I e=lo(q+2*p,Q-square(u)-square(v)-hi(v,u))/6;
    if(b<Q||c<hf(34,100)||e<0)return 2*Q;
    if(lo(b,b)<2*c||4*lo(b,c)<6*e||4*lo(c,c)+6*lo(b,e)<12*f)return 2*Q;
    I z=hi(v,u+v);
    I rem=upper(W(square(v))*cube(z),2*(Q-z));
    constexpr int n=128;
    I total=Q;
    for(int j=1;j<=6*n;j++){
        I t=j*(Q/n);
        I y=lo(t,b+lo(t,c+lo(t,e+lo(t,f))));
        total+=(j==6*n?1:2)*expAt(y);
    }
    I integral=upper(total,2*n)+hf(1,50000000);
    I value=integral-q/2+upper(hi(square(u),b),8);
    return upper(W(value)*expMinus(a,true),expMinus(rem,false));
}
I sum(I q,I u,I p,I v,I rate,bool forced){
    if(q<=Q/64){
        if(forced){
            I factor=lo(q,rate),term=rate;
            for(int i=2;i<=12;i++){term=lo(term,factor);rate+=term/i;}
        }
        return integrated(q,u,p,v,rate);
    }
    I r=forced?Q-lo(q,rate):expMinus(lo(q,rate),true);
    I w=hi(u,r),total=w;
    for(int j=1;j<=4096;j++){
        if(W(j)*q*(q+p)>=W(Q)*Q)return total;
        // Nonnegative increment uses upper q and lower denominator.
        // Nonpositive increment uses lower q and upper denominator.
        I t=v-j*q;
        I den=Q-(j+1)*(t>0?hi(u,v):lo(q,p));
        if(den<=0)return 2*Q;
        if(t>0&&W(u)*t>W(Q)*den)return 2*Q;
        I increase=upper(W(t>0?u:q)*t,den);
        if(increase<=-Q)return total;
        w=hi(hi(w,r),Q+increase);
        total+=w;
        if(total>2*Q)return 2*Q;
    }
    throw runtime_error("sum limit");
}
bool possible(I q,I u,I h,I H,int minQuota){
    if(q==0)return true;
    W numerator=W(Q)*Q;
    W last=numerator/(W(q)*h);
    W first=(numerator-1)/(W(u)*H)+1;
    return last>=minQuota&&first<=last;
}
bool test(I d,I u,I e,I v){
    I h=u+v;
    I x=lf(27,10)+e/2-upper(W(u)*3,10);
    I y=lf(27,10)-square(v)-upper(W(u)*13,20);
    I X=hf(27,10)+upper(v,2)-3*d/10;
    I Y=hf(27,10)-lo(e,e)-13*d/20;
    I c=hf(1525,10000)+upper(W(v)*1175,10000)-lo(e,e)*15/1000
       -lo(d,e)/10-lo(d,d)*103/1000;
    I A=(lo(d,d)+lo(e,e)+lo(e,d))/12-upper(hi(cube(h),cube(u)+cube(v)),120);
    I bound=Q/2-A;
    I target=lo(Q-hi(u,v),expMinus(bound-A+hi(c,X+Y-lo(e,bound)),false));
    I f=lower(W(Q)*(Q-expMinus(lo(h,y),true)),h);
    I total=sum(d,u,e,v,x,false)+sum(e,v,d,u,f,true);
    // Even when a failed summation returns 2 the comparison cannot pass.
    check(target<Q/2);
    return hi(hf(398943,1000000),total)<target;
}
I leaves=0,excluded=0;
int deepest=0;
void prove(I d,I e,I dx,I dy,int depth){
    I u=d+dx,v=e+dy;
    if(!possible(d,u,d+e,u+v,6)||!possible(e,v,d+e,u+v,5)){
        excluded++;return;
    }
    if(depth>=9&&test(d,u,e,v)){
        leaves++;
        deepest=max(deepest,depth);return;
    }
    if(depth>=38){
        cerr<<double(d)/Q<<" "<<double(e)/Q<<endl;
        throw runtime_error("unresolved box");
    }
    if(dx>dy||(dx==dy&&d<e)){
        prove(d,e,dx/2,dy,depth+1);
        prove(d+dx/2,e,dx/2,dy,depth+1);
    }else{
        prove(d,e,dx,dy/2,depth+1);
        prove(d,e+dy/2,dx,dy/2,depth+1);
    }
}
int main(){
    for(I j=0;j<=32*resolution;j++)values[j]=expMinus(j*(Q/resolution),true);
    prove(0,0,Q/2,Q/2,0);
    cout<<"Independent large-quota proof verified "<<leaves<<" rectangles, "
        <<excluded<<" integral exclusions, deepest bisection "<<deepest<<endl;
}
