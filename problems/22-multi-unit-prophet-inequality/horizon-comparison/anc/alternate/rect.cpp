// Second enclosure of the rectangular Bellman comparison.
// Uses the same input plans but none of the primary headers.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cmath>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128;
constexpr I money=I(1)<<46, probability=I(1)<<30;
constexpr I height=I(1)<<29, weight=I(1)<<36;
inline void require(bool q,const char* msg){if(!q)throw runtime_error(msg);}
I toI(W x){require(x>=0&&x<(W(1)<<62),"out of range");return I(x);}
I ceilDiv(W a,W b){require(a>=0&&b>0,"ceil");return toI((a+b-1)/b);}
I root(int k,int m){
    // Exact floor of D * money. k=0 denotes the upper root sqrt(m).
    W lhs=1,rhs=W(100)*money;
    W a=W(m)*money*money*(k?k:1),b=k?k+m:1;
    while(lhs+1<rhs){
        W u=(lhs+rhs)/2;
        if(u*u*b<=a)lhs=u;
        else rhs=u;
    }
    return toI(lhs);
}
I lower(int k,int m){
    if(!k)return toI(W(root(64*m,m))*(1525*m-1030)/(10000*m))-1;
    I a=15250-(k==1?820:k==2?85:0);
    W delta=W(a)*k*m*(k+m)-1500*W(m)*m-10000*W(k)*m-10300*W(k)*k;
    return toI(W(root(k,m))*delta/(W(100000)*k*m*(k+m)))+
           toI(W(1175)*m*money/(10000LL*(k+m)))-1;
}
struct Interval{I lo,hi;};
constexpr I unit=I(1)<<55;
Interval tail(int n,int k,I p){
    int center=int((n+1)*p/probability);
    W mode=W(1)<<70,sum=mode,left=center<k?mode:0;
    W mass=mode;
    for(int i=center;i>0&&mass>0;i--){
        mass=mass*i*(probability-p)/((n-i+1)*p);
        sum+=mass;
        if(i<=k)left+=mass;
    }
    mass=mode;
    for(int i=center;i<n&&mass>0;i++){
        mass=mass*(n-i)*p/((i+1)*(probability-p));
        sum+=mass;
        if(i+1<k)left+=mass;
    }
    constexpr int bits=19;
    W base=sum>>bits,den=(sum+W(n)*(n+1))>>bits;
    W lo=left>>bits,hi=(left+W(n)*k)>>bits;
    return {toI(lo*unit/(den+1)),ceilDiv((hi+1)*unit,base)};
}
struct Choice{I p,f;};
struct Plan{
    int a,b,m,M,R,span,stride;
    vector<Choice> choices;
    bool read(){
       int n;
       if(!(cin>>a>>b>>m>>M>>R>>span>>stride>>n))return false;
       require(0<=a&&a<=b&&b<=192000&&2<=m&&m<=M&&M<=6000,"range");
       require(4<=R&&R<=128&&0<=n&&n<=64&&40<=span&&span<=300&&stride>=1,"grid");
       require((a>0&&b>0)||(a==0&&b==0&&M<=3000),"group");
       choices.resize(n+1);
       I last=0,old=0;
       for(auto& t:choices){
          require(bool(cin>>t.p>>t.f),"truncated plan");
          require(t.p>last&&t.p<=(b?probability-1:probability)&&old<=t.f&&t.f<=2*money,"menu");
          last=t.p;old=t.f;
       }
       require(choices[0].f==0,"not free");
       return true;
    }
    I cost(I c)const{
        I top=choices.back().p;
        if(!b){require(top==probability&&choices.size()==1,"limit");return 0;}
        I r=money-c/b;
        require(ceilDiv(W(r)*M*tail(b+m,b,top).hi,unit)<=c,"cap");
        if(choices.size()==1)return 0;
        auto first=tail(b+m,b+1,top),second=tail(b+m-1,b,top);
        // Direct beta first moments over [p,top]. Weighting by A for A~Beta(b,m)
        // changes the parameters to b+1,m and gives the factor b/(b+m).
        I last=0;
        W bill=0;
        for(int i=1;i<int(choices.size());i++){
           auto z=choices[i-1],q=choices[i];
           W df=W(q.f-z.f)*probability,dx=q.p-z.p;
           I delta=max<I>(0,ceilDiv(df,dx)-last);
           last=toI(df/dx);
           I firstPart=tail(b+m,b+1,z.p).hi-first.lo;
           I secondPart=tail(b+m-1,b,z.p).lo-second.hi;
           W moment=W(b)*firstPart-W(b+m)*z.p*secondPart/probability+1;
           I factor=ceilDiv(W(delta)*(probability-z.p),probability);
           require(moment>=0&&moment<(W(1)<<70)&&factor<(I(1)<<56),"moment");
           bill+=ceilDiv(moment*factor,unit);
        }
        return ceilDiv(bill*r*M,m*money);
    }
};
// Inverse parameter t, with w=M*t^(M-1) and f(w)=(M-1)*t^M.
constexpr I lattice=I(1)<<61, jumpScale=I(1)<<35;
I power(I t,int n,bool up){
    I agg=lattice;
    W add=up?lattice-1:0;
    while(n){
        if(n%2)agg=I((W(agg)*t+add)>>61);
        t=I((W(t)*t+add)>>61);
        n/=2;
    }
    return agg;
}
I upperJump(int i,int R,int M,I cutoff){
    if(I(i)*probability<=R*(probability-cutoff))return jumpScale;
    // Newton proposes t. The integer test certifies t <= t_true.
    double y=i/double(R),p=cutoff/double(probability);
    double r=pow(y/M,1./(M-1));
    for(int j=0;j<12;j++){
        double q=pow(r,M-1);
        double err=(1-p)+q*(M*p+(1-p)*(M-1)*r)-y;
        double deriv=q*M*(M-1)*(p/r+1-p);
        double next=r-err/deriv;
        if(!(next>0&&next<r))break;
        r=next;
    }
    require(isfinite(r)&&0<r&&r<=1.01,"inverse proposal");
    I t=min(lattice,I(r*lattice));
    I inc=1024;
    for(;;){
        W coefficient=W(probability)*M*lattice-W(probability-cutoff)*(M-1)*(lattice-t);
        // The coefficient is p*M+(1-p)*(M-1)*t.
        coefficient-=W(probability-cutoff)*lattice;
        W left=W(R)*power(t,M-1,true)*ceilDiv(coefficient,lattice);
        W right=W(lattice)*(I(i)*probability-R*(probability-cutoff));
        if(left<=right)break;
        t=max<I>(0,t-inc);
        inc=min(lattice,inc+inc);
    }
    W slope=W(M-1)*(lattice-t)+lattice;
    // The nonnegative product power*slope/lattice is at most lattice.
    // Evaluate after downscaling slope to avoid squaring large integers.
    W benefit=(W(power(t,M-1,false))*(slope>>16))>>45;
    return max<I>(1,ceilDiv((lattice-benefit)*jumpScale,lattice));
}
struct Row{
    int li,ri;
    I s0,s1,r0,r1;
    W fee;
    Row(I g,int R,I prev,Choice current){
        I l=ceilDiv(W(g)*R*(probability-prev),jumpScale);
        I r=ceilDiv(W(g)*R*current.p,jumpScale);
        li=int(l/probability);ri=int(r/probability);
        I f=l%probability,z=r%probability;
        W den=W(l)*probability+W(r)*min(l,probability);
        // Round every nonnegative interpolation coefficient upwards independently.
        s0=ceilDiv(W(weight)*r*(min(l,probability)-f),den);
        s1=ceilDiv(W(weight)*r*f,den);
        r0=ceilDiv(W(weight)*l*(probability-z),den);
        r1=ceilDiv(W(weight)*l*z,den);
        fee=(W(weight)*l*probability/den)*(current.f/(money/height));
    }
    I next(const I *now,const I *old)const{
        W v=W(now[-li])*s0+W(now[-li-1])*s1+W(old[ri])*r0+W(old[ri+1])*r1;
        return v<=fee?0:I((v-fee+weight-1)>>36);
    }
};
I solve(const Plan& h){
    const int R=h.R,M=h.M,n=int(h.choices.size());
    int J=int(ceilDiv(W(root(h.a?h.a:64*h.m,h.m))*h.span*R,100*money));
    int C=J+R+3;
    require(0<J&&J<200*R,"span");
    vector<I> in(2*C+1),out(in.size());
    vector<Row> transitions;
    vector<I> jumps;
    I first=min(probability-1,h.choices[0].p);
    for(int i=0;i<=M*R;i+=h.stride){
        I g=upperJump(i,R,M,first);jumps.push_back(g);
        I prev=first;
        for(Choice opt:h.choices){
            transitions.emplace_back(g,R,prev,opt);
            prev=opt.p;
        }
    }
    for(int i=1;i<=C;i++)in[C+i]=ceilDiv(W(i)*height,R);
    for(int b=1;b<M;b++){
        int last=min(J,(M-b)*R);
        for(int i=-J;i<=last;i++){
            I *p=&out[i+C];
            const I *before=&in[i+C];
            int y=i+b*R;
            *p=0;
            if(y<=0){
                if(i==-J)fill(out.begin(),out.begin()+C-J,I(0));
                continue;
            }
            I best=*before;
            int cell=y/h.stride;
            if(i==-J){
                for(auto q:h.choices){
                    I kick=ceilDiv(W(jumps[cell])*R*q.p,jumpScale);
                    int d=int(kick/probability);
                    I rem=kick%probability;
                    I average=ceilDiv(W(probability-rem)*before[d]+W(rem)*before[d+1],probability);
                    best=max(best,average-q.f/(money/height));
                }
                // The next selection can overshoot the lower endpoint.
                // It uses THIS column, so extend its edge before computing
                // any of the remaining entries, including the first neighbour.
                fill(out.begin(),out.begin()+C-J,best);
            }else{
                const Row* rule=transitions.data()+n*cell;
                for(int j=0;j<n;j++)best=max(best,rule[j].next(p,before));
            }
            require(best<250*height,"height");
            *p=best;
        }
        for(int i=1;last+i<=C;i++)out[C+last+i]=out[C+last]+ceilDiv(W(i)*height,R);
        out.swap(in);
    }
    return in[C]*(money/height);
}
int main(int argc,char**argv){
    int l=1,r=100000;
    if(argc==3){l=stoi(argv[1]);r=stoi(argv[2]);}
    require((argc==3||argc==1)&&1<=l&&l<=r&&r<=100000,"row limits");
    int j=0;
    Plan h;
    while(h.read()){
        j++;
        if(j<l||j>r)continue;
        try{
            I c=lower(h.a,h.m);
            I bill=h.cost(c);
            I y=solve(h);
            require(W(c-y-bill)*1000>=root(h.b,h.M)+1,"margin");
            cout<<j<<" "<<c<<" "<<y<<" "<<bill<<"\n";
            if(j%100==0)cout.flush();
        }catch(const exception& e){
            cerr<<"failure in row "<<j<<": "<<e.what()<<"\n";return 1;
        }
    }
    require(j>=l&&cin.eof(),"input rows");
}
