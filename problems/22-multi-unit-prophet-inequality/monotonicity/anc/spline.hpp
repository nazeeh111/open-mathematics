#pragma once
#include "budget.hpp"
#include "price.hpp"
#include <array>

namespace spline {
using std::min;
using std::max;
using fixed::S;
using fixed::hi;
using fixed::lo;
using fixed::sqrtDown;
using fixed::sqrtUp;

struct Box {
    bool clamp;
    int k;
    I hL,hU,dL,dU,pL,pU,lag,loss,multiplier;

    void lower(I el) {
        // d <= dU, e >= el. The loss polynomial decreases in d and increases in e.
        loss=lo(1525,10000)+1175*el/10000
             -fixed::ceilq(15*fixed::squareUp(el),1000)
             -fixed::ceilq(fixed::up(dU,el),10)
             -fixed::ceilq(103*fixed::squareUp(dU),1000);
        if(k==2)loss-=hi(85,100000);
        if(k==1)loss-=hi(82,10000);
        check(loss>0 && loss<S && el>=0 && el<=S,"positive bound");
    }
    I totalFee(const Fee& f)const{
        check(k==f.k,"gamma index");
        if(clamp)return f.cost+f.atOne();
        return up(W(multiplier)*f.cost,S);
    }

    static Box selection(int l,int u,int m){
        check(1<=l&&l<=u&&u<=720&&(m==3001||m==6001),"selection range");
        Box x{};
        x.k=l;
        x.hL=sqrtDown(lo(1,u));
        x.hU=sqrtUp(hi(1,l)+hi(1,m));
        x.dL=0;
        x.dU=sqrtUp(hi(u,I(m)*(m+u)));
        I e=sqrtDown(lo(m,I(u)*(m+u)));
        x.lower(e);
        I r=S-fixed::dn(x.loss,e);
        x.multiplier=fixed::up(r,hi(m+u,m));
        x.lag=up(T,m);
        x.pL=0;
        budget::Group group(l,u,m,m);
        x.pU=group.top*(S/budget::P);
        check(W(group.top)*(m+u)>=W(u)*budget::P,"cap below mean");
        return x;
    }

    static Box large(int l,int u,int a,int b){
        // l <= D <= u (u=0 means no upper endpoint), a/1000 <= k/N <= b/1000 and M >= 3001.
        check(24<=l&&((l<u&&u<=90)||(l==90&&u==0))&&0<=a&&a<b&&b<=1000,"large range");
        Box x{};
        x.clamp=true;
        x.hL=u==0?0:lo(1,u);
        x.hU=hi(1,l);
        x.dL=u==0?0:lo(a,1000*u);
        x.dU=min(hi(b,1000*l),sqrtUp(hi(b,1000*3001)));
        x.pL=lo(a,1000);
        x.pU=S;
        x.lag=min(up(T,3001),up(W(T)*b,1000*l*l));
        x.k=min(4096,max(1000*l*l,3001*a)/(1000-a));
        x.lower(u==0?0:lo(1000-b,1000*u));
        x.multiplier=S;
        return x;
    }
};

// Return the ceiling for signed numerator and positive denominator.
inline I ceiling(W x,W den){
    check(den>0,"signed denominator");
    W r=x>0?(x+den-1)/den:x/den;
    check(-(W(1)<<55)<=r&&r<=(W(1)<<55),"coefficient range");
    return I(r);
}

struct Field {
    Row v,fall,rise;
    explicit Field(const Row& data,int J,int end):v(data),fall(end+2),rise(end+2){
        check(int(v.size())==2*J+2 && v[0]>=0 && v.back()<5000*U,"array");
        I prev=0;
        for(int i=1;i<int(v.size());i++){
            check(v[i]>=0&&v[i]<=5000*U,"ordinate");
            I gap=v[i]-v[i-1];
            check(prev<=gap&&gap<=U,"convexity");
            prev=gap;
        }
        check(prev==U&&v[2*J]>=J*U,"affine tail");
        while(int(v.size())<end+2)v.push_back(v.back()+U);
        I old=0,growth=0;
        for(int j=0;j<=end;j++){
            int l=max(0,j-1);
            I cur=v[l]+v[j+1]-2*v[j];
            growth+=max<I>(0,cur-old);
            old=cur;
            check(0<=cur&&cur<=growth&&growth<=U,"curvature variation");
            rise[j+1]=2*rise[j]-rise[l]+growth;
            fall[j+1]=2*fall[j]-fall[l]+cur-growth;
        }
    }
};

struct Polynomial {
    I c,b,a;
    Polynomial(const Row& v,int i){
        I p=v[max(0,i-1)],q=v[max(0,i)],r=v[max(0,i+1)];
        c=p+q;b=2*(q-p);a=r+p-2*q;
    }
    // Twice a Bernstein coefficient in ordinates scaled by A^2, and
    // its derivative with respect to grid coordinate scaled by A.
    W bern(I x,I y)const{
        return W(c)*A*A+W(b)*(x+y)*(A/2)+W(a)*x*y;
    }
    W derivative(I x,I y)const{
        return W(b)*A+W(a)*(x+y);
    }
};

struct Stencil {
    I a,b,ra,rb;
    int ja,jb;
    Stencil(I h,I p,I g,int R,bool upper){
        I z=upper?fixed::up(h,g*(S/T)):fixed::dn(h,g*(S/T));
        I w=upper?fixed::up(z,p):fixed::dn(z,p);
        a=upper?up(W(R)*A*z,S):I(W(R)*A*z/S);
        b=upper?up(W(R)*A*w,S):I(W(R)*A*w/S);
        check(0<=b&&b<=a&&a<=R*A*2,"offsets");
        ra=a%A;rb=b%A;
        ja=int(a/A);jb=int(b/A);
    }
    // Bernstein coefficients of the divided difference, without G^2.
    void apply(const Row& v,int i,I l,I r,I* out,int R)const{
        Polynomial p(v,i),pa(v,i-ja-(l<ra)),pb(v,i-jb-(l<rb));
        I da=(l<ra?A:0)-ra,db=(l<rb?A:0)-rb;
        for(int j=0;j<3;j++){
            I s=j==2?r:l,t=j==0?l:r;
            if(!a){out[j]+=ceiling(W(p.a)*R,2);continue;}
            W y=pa.bern(s+da,t+da),x=p.bern(s,t);
            W num,den;
            if(!b){
                num=y-x+a*p.derivative(s,t);
                den=W(2)*a*a;
            }else if(b==a){
                num=x-y-a*pa.derivative(s+da,t+da);
                den=W(2)*a*a;
            }else{
                W z=pb.bern(s+db,t+db);
                num=(a-b)*(x-z)+b*(y-z);
                den=W(2)*a*b*(a-b);
            }
            out[j]+=ceiling(num*R,den);
        }
    }
};
struct Test {
    int R,J,end;
    const Box& box;
    const Fee& fee;
    Row dates;
    std::vector<Field> data;
    Test(int r,int center,const Box& x,const Fee& f):R(r),J(center),box(x),fee(f){
        check(50<=R&&R<=320&&J>=R&&J<=2*R,"mesh range");
        check(0<=x.hL&&x.hL<=x.hU&&x.hU<=S*2&&x.lag>0&&x.lag<=T/2000,"mesh constants");
        check(0<=x.pL&&x.pL<=x.pU&&x.pU<=S,"cutoffs");
        end=2*J+int(up(W(x.hU)*R,S))+2;
        check(end<2100,"spatial size");
    }
    void add(I t,const Row& v){
        check(0<=t&&t<=T&&(dates.empty()?t==0:t>dates.back()),"time knot");
        dates.push_back(t);
        data.emplace_back(v,J,end);
    }
    I profile(int i,I t)const{
        int n=2*(i-J)-1;
        W a=W(n)*(n<0?box.dU:box.dL)*T;
        I x=t-box.lag+down(a,2*R*S);
        I g=gupper(x);
        check(0<=g&&g<=T,"profile");
        return g;
    }
    I error(int j,Row& local)const{
        local.assign(2*J+1,-10000*U);
        I t=dates[j],dt=dates[j+1]-t,best=0;
        I last=min(T,dates[j+1]+box.lag);
        int hstop=int(std::lower_bound(dates.begin()+j+1,dates.end(),last)-dates.begin());
        for(int i=0;i<=end;i++){
            Polynomial old(data[j].v,i),now(data[j+1].v,i);
            I g=profile(i,t);
            Stencil pos(box.hU,box.pU,g,R,true),neg(box.hL,box.pL,g,R,false);
            std::array<I,6> cuts{0,A,pos.ra,pos.rb,neg.ra,neg.rb};
            std::sort(cuts.begin(),cuts.end());
            for(int e=0;e<5;e++){
                I l=cuts[e],r=cuts[e+1];
                if(l==r)continue;
                I qmax[3]={},previous[3]={};
                for(int h=j;h<=hstop;h++){
                    I cur[3]={};
                    pos.apply(data[h].fall,i,l,r,cur,R);
                    neg.apply(data[h].rise,i,l,r,cur,R);
                    for(int c=0;c<3;c++){
                        if(h==hstop&&dates[h]>last){
                            I w=last-dates[h-1],v=dates[h]-last;
                            cur[c]=ceiling(W(w)*cur[c]+W(v)*previous[c],w+v);
                        }
                        qmax[c]=max(qmax[c],cur[c]);
                        previous[c]=cur[c];
                    }
                }
                for(int c=0;c<3;c++){
                    I s=c==2?r:l,u=c==0?l:r;
                    I x=up(W(qmax[c])*g*g,T*T);
                    I cost=up(W(dt)*fee.upper(x),T);
                    I inc=down(now.bern(s,u)-old.bern(s,u),2*R*A*A);
                    best=max(best,cost-inc);
                    if(i<=2*J)local[i]=max(local[i],cost-inc);
                }
            }
        }
        return best;
    }
    I root()const{
        const Row& v=data.back().v;
        return up(W(v[J-1])+6*v[J]+v[J+1],8*R);
    }
};
} // namespace spline
