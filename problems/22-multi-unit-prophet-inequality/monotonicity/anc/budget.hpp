#pragma once
#include "exact.hpp"
#include <array>
#include <utility>

// The constants S, I, W and the directed operations are defined in exact.hpp.
namespace budget {
using namespace fixed;
using std::min;
using std::max;
using std::vector;
constexpr I P=I(1)<<30;
constexpr I DP=I(1)<<29, H=I(1)<<26;
constexpr I C=I(1)<<58;

struct Count {
    I tail,call,callUpper;
};
inline Count count(int k,int m,I p){
    need(0<=p&&p<P && k>0&&m>0&&k+m<=300000,"binomial range");
    int n=k+m,mode=int((n+1)*p/P);
    W total=0,prob=0,loss=0;
    auto add=[&](int j,I v){
        total+=v;
        if(j<k){prob+=v;loss+=W(k-j)*v;}
    };
    add(mode,C);
    I w=C;
    for(int j=mode;j>0&&w>0;j--){
        w=I(W(w)*j*(P-p)/((n-j+1)*p));
        add(j-1,w);
    }
    w=C;
    for(int j=mode;j<n&&w>0;j++){
        w=I(W(w)*(n-j)*p/((j+1)*(P-p)));
        add(j+1,w);
    }
    // Floor errors are at most n units per weight when moving away from the mode.
    const W t1=total+W(n)*(n+1),l1=loss+W(n)*k*(k+1)/2;
    const I unit=I(1)<<20;
    I lo=I(total/unit),hi=ceilq(t1,unit);
    // Compute loss and tail on a coarser lattice before division.
    W lt=(loss/unit)*S/hi;
    need(lt<=(W(1)<<62),"call range");
    return {ceilq(((prob+W(n)*k+unit-1)/unit)*S,lo),
            I(lt),ceilq(((l1+unit-1)/unit)*S,lo)};
}
inline I floorLoss(int k,int m){
    need(k>=1&&m>=2&&m<=20000&&k+m<=300000,"loss range");
    I sq=lo(I(k)*m,k+m),root=sqrtDown(sq);
    I hiRoot=sqrtUp(hi(I(k)*m,k+m));
    I d=ceilq(hiRoot,m),e=ceilq(hiRoot,k);
    I val=lo(1525,10000)+1175*(root/k)/10000-ceilq(15*squareUp(e),1000)
        -ceilq(up(d,e),10)-ceilq(103*squareUp(d),1000);
    if(k==2)val-=hi(85,100000);
    if(k==1)val-=hi(82,10000);
    return dn(root,val);
}
struct Group{
    int k,K,m,M;
    I c,r,top;
    Count info;
    // Free rule for all k >= 64 M. The sentinel top=P enlarges both shifts.
    explicit Group(int m,int M):k(64*m),K(64*M),m(m),M(M),c(0),r(0),top(P),info{}{
        need(2<=m&&m<=M&&M<=3000,"infinite group");
        c=dn(sqrtDown(lo(64*m,65)),lo(1525,10000)-hi(103,1000*m));
    }
    explicit Group(int k,int K,int m,int M):k(k),K(K),m(m),M(M),c(0),r(0),top(0),info{}{
        need(k>=1&&k<=K&&m>=2&&m<=M&&M<=20000&&K+M<=300000,"group");
        need(m>=6||(k==K&&m==M&&k<64*m),"small group");
        c=floorLoss(k,m);
        r=S-c/K;
        I b=P,a=I(K)*P/(K+m);
        while(b-a>1){
            I x=(a+b)/2;
            Count z=count(K,m,x);
            if(W(M)*up(r,z.tail)<=c){b=x;info=z;}
            else a=x;
        }
        top=b;
        need(top<P&&W(M)*up(r,info.tail)<=c,"cap");
    }
};
struct Action {
    I p,fee;
};
struct Menu{
    vector<Action> opt;
    I charge=0;
    explicit Menu(const Group& h,vector<Action> data):opt(std::move(data)){
        need(!opt.empty()&&opt.size()<=100&&opt.back().p==h.top&&opt[0].fee==0,"prices");
        I last=0,total=0;
        // (K+m) Pr(Beta(K,m)>top/P) = [m Pr(Beta(K,m+1)>top/P)+call]/(1-top/P).
        // The tail stored in Count is an upper bound. Compute a lower one here.
        if(h.top==P){need(opt.size()==1,"free rule");return;}
        I tail=lowerTail(h.K,h.m,h.top);
        W ss=(W(h.m)*tail+h.info.call)*P/(P-h.top);
        need(ss<(W(1)<<62),"tail scaling");
        I suffix=I(ss);
        for(int j=0;j<int(opt.size());j++){
            auto a=opt[j];
            need(0<a.p&&a.p<=h.top&&0<=a.fee&&a.fee<=2*S,"action range");
            if(!j)continue;
            auto b=opt[j-1];
            need(b.p<a.p&&b.fee<=a.fee,"action order");
            I slope=ceilq(W(a.fee-b.fee)*P,a.p-b.p);
            I wt=ceilq(W(max<I>(0,slope-last))*(P-b.p),P);
            last=I(W(a.fee-b.fee)*P/(a.p-b.p));
            Count z=count(h.K,h.m,b.p);
            I sub=I(W(suffix)*(h.top-b.p)/P);
            I pay=max<I>(0,z.callUpper-h.info.call-sub);
            total+=up(wt,pay);
            need(total<256*S,"charge range");
        }
        charge=ceilq(W(up(total,h.r))*h.M,h.m);
    }
    static I lowerTail(int k,int m,I p){
        int n=k+m,mode=int((n+1)*p/P);
        I w=C;
        W total=w,prob=mode<k?w:0;
        for(int j=mode;j>0&&w;j--){
           w=I(W(w)*j*(P-p)/((n-j+1)*p));
           total+=w;
           if(j-1<k)prob+=w;
        }
        w=C;
        for(int j=mode;j<n&&w;j++){
           w=I(W(w)*(n-j)*p/((j+1)*(P-p)));
           total+=w;
           if(j+1<k)prob+=w;
        }
        return I(prob*S/(total+W(n)*(n+1)));
    }
};

// Verify g >= G_M(y-(1-p)g) by raising to the power M-1.
inline bool enough(int i,int R,int M,I p,I g){
    need(0<=g&&g<=P,"jump range");
    if(g==P)return true;
    W q=W(P)*P,a=W(i)*q-W(R)*(P-p)*g,b=W(i-R)*q+W(R)*p*g;
    if(a<=0||b<=0)return false;
    if(b*M>=a*(M-1))return true;
    // The ratio [b/(M-1)] / [a/M] may be obtained after rounding its
    // numerator and denominator to the common scale 2^58.
    I x=ceilq(a,4*R*M);
    I y=I(b/(4*R*(M-1)));
    if(y<=0||x>C)return false;
    I z=I(W(y)*C/x),r=C;
    for(int n=M-1;n;n>>=1){
       if(n&1)r=I(W(r)*z/C);
       z=I(W(z)*z/C);
    }
    return r>=x;
}
inline I jump(int i,int R,int M,I p){
    if(W(i)*P<=W(R)*(P-p))return P;
    double y=double(i)/R,a=double(p)/P,r=1.,m=M-1;
    for(int n=0;n<10;n++){
        double x=max(0.,y-(1-a)*r),z=std::pow(x/M,1./m);
        double s=1-x+m*z*x/M-r;
        r+=s/(a+(1-a)*z);
        if(std::abs(s)<1e-12)break;
    }
    need(std::isfinite(r)&&std::abs(r)<10,"jump proposal");
    I g=std::clamp<I>(I(std::llround(r*P))+4,1,P);
    I extra=8;
    while(!enough(i,R,M,p,g)){g=min(P,g+extra);extra*=2;}
    return g;
}

struct Rule{
    int left,right;
    I nearS,farS,nearR,farR,sub;
    I edgeR,edgeSub;
    Rule(int R,I g,I cut,Action a){
        I s=ceilq(W(R)*(P-cut)*g,P),t=ceilq(W(R)*a.p*g,P);
        left=int(s/P);right=int(t/P);
        I x=s%P,y=t%P;
        // The selection child can self-loop. Remove that coefficient before
        // rounding. Shift the remaining probabilities towards higher values.
        W den=W(s)*P+W(t)*min(P,s);
        I select=I(W(t)*min(P,s)*DP/den);
        farS=left?I(W(select)*x/P):select;
        nearS=select-farS;
        I reject=DP-select;
        nearR=I(W(reject)*(P-y)/P);
        farR=reject-nearR;
        sub=I((W(a.fee)*H*DP/S)*(W(s)*P)/den);
        edgeR=I(W(P-y)*DP/P);
        edgeSub=I(W(a.fee)*H*DP/S);
    }
    inline I val(const I* leftRow,const I* rightRow)const{
        I sum=nearS*leftRow[-left]+farS*leftRow[-left-1]+
              nearR*rightRow[right]+farR*rightRow[right+1]-sub;
        return sum<=0?0:(sum+DP-1)>>29;
    }
    inline I edge(const I* rightRow)const{
        I sum=edgeR*rightRow[right]+(DP-edgeR)*rightRow[right+1]-edgeSub;
        return sum<=0?0:(sum+DP-1)>>29;
    }
};

inline I evaluate(const Group& h,const Menu& menu,int R,int span100,int stride){
    need(R>=4&&R<=128&&span100>=40&&span100<=300&&stride>=1&&stride<=1024,"mesh");
    int J=int(ceilq(W(R)*span100*sqrtUp(hi(I(h.k)*h.m,h.k+h.m)),100*S));
    need(J>0&&J<200*R,"extent");
    int center=J+R+2,length=2*center+1;
    vector<I> u(length),v(length);
    for(int i=center;i<length;i++)v[i]=ceilq(W(i-center)*H,R);
    int n=int(menu.opt.size()),M=h.M;
    vector<Rule> table;
    int points=M*R/stride+1;
    table.reserve(size_t(points)*n);
    for(int i=0;i<points;i++){
        I upper=jump(i*stride,R,M,min(P-1,menu.opt[0].p));
        for(int j=0;j<n;j++)table.emplace_back(R,upper,min(P-1,menu.opt[j?j-1:0].p),menu.opt[j]);
    }
    // X=(y-b) on a mesh of spacing 1/R. Column b-1 is v.
    for(int b=1;b<M;b++){
        int l=max(-J,1-R*b),r=min(J,R*(M-b)),base=b*R;
        std::fill(u.begin(),u.begin()+center+l,0);
        for(int i=l;i<=r;i++){
            const Rule* t=table.data()+size_t((base+i)/stride)*n;
            I* cur=u.data()+center+i;
            *cur=0;
            const I* old=v.data()+center+i;
            I best=*old;
            if(i==-J){
                for(int j=0;j<n;j++)best=max(best,t[j].edge(old));
                std::fill(u.data(),cur,best);
            }else{
                for(int j=0;j<n;j++)best=max(best,t[j].val(cur,old));
            }
            need(best<240*H,"potential");
            *cur=best;
        }
        for(int i=center+r+1;i<length;i++)u[i]=u[center+r]+ceilq(W(i-center-r)*H,R);
        std::swap(u,v);
    }
    return v[center]*(S/H);
}
} // namespace budget
