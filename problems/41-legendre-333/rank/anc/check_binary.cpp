// A second binary search. Normalize the support by its centroid.
// Use all elements of the norm-one group, and look up solutions with
// prescribed norm and trace. Coordinates are relative to 1 and zeta^18.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using Bits=uint64_t;
constexpr Bits ALL=(Bits(1)<<37)-1;
constexpr int q=1<<18,id=q-1;
#define check(x) do {if(!(x)){ cerr<<"failure "<<__LINE__<<"\n";exit(2); }}while(false)
static int pop(Bits b){return __builtin_popcountll(b);}
static Bits sh(Bits x,int k){
    return ((x<<k)&ALL)^(x>>(37-k));
}
static Bits conv(Bits x,Bits y){
    Bits r=0;
    while(x){
        r^=sh(y,__builtin_ctzll(x));x&=x-1;
    }
    return r;
}
static Bits pw(Bits x,int k){
    Bits y=ALL-1;
    for(;k;k>>=1,x=conv(x,x))if(k%2)y=conv(y,x);
    return y;
}
static Bits sub(Bits x,int j){
    Bits v=0;
    while(x){
        int i=63-__builtin_clzll(x);
        v^=Bits(1)<<(i*j%37);
        x^=Bits(1)<<i;
    }
    return v;
}
static Bits bar(Bits x){return sub(x,36);}
static int half(Bits y){
    check(bar(y)==y&&!(y&1));
    return int(y>>19);
}
static Bits realword(int v){
    Bits u=Bits(v)<<19;
    return u^bar(u);
}
static int logarithm[q],power[2*q],sroot[q],inv[q];
static int times(int a,int b){
    if(!a||!b)return 0;
    return power[logarithm[a]+logarithm[b]];
}
struct Pair{int a,b;};
static Pair units[q+1],fiber[q];
static int recipsigma;
static void init(){
    // The even ideal has identity all positions except zero. The
    // subgroup orders here are 262143 and 262145.
    Bits gen=0;
    for(int i=id-1;i>0;i--){
        Bits v=realword(i);
        bool ok=true;
        for(int d:{3,7,19,73})if(pw(v,id/d)==ALL-1)ok=false;
        if(ok){gen=v;break;}
    }
    check(gen);
    Bits v=ALL-1;
    for(int i=0;i<id;i++){
        int x=half(v);
        check(x&&(x!=id||!i));
        logarithm[x]=i;power[i]=power[i+id]=x;
        v=conv(gen,v);
    }
    check(v==ALL-1);
    for(int k=1;k<q;k++){
        sroot[times(k,k)]=k;
        inv[k]=power[id-logarithm[k]];
    }
    for(int k=1;k<q;k++)check(times(k,inv[k])==id&&times(sroot[k],sroot[k])==k);
    gen=0;
    for(Bits a=3;a<5000;a++)if(pop(a)%2==0){
        Bits g=pw(a,id);
        bool ok=true;
        for(int d:{5,13,37,109})if(pw(g,(q+1)/d)==ALL-1)ok=false;
        if(ok){gen=g;break;}
    }
    check(gen&&conv(gen,bar(gen))==ALL-1);
    recipsigma=inv[1];
    for(auto& p:fiber)p={-1,-1};
    v=ALL-1;
    int count=0;
    for(int j=0;j<=q;j++){
        check(v!=ALL-1||j==0);
        int t=half(v^bar(v)),b=times(t,recipsigma);
        int a=half(v^sh(realword(b),18));
        units[j]={a,b};
        if(fiber[t].a<0){
            fiber[t]=units[j];count++;
        }else check((fiber[t].a^t)==a&&fiber[t].b==b);
        v=conv(v,gen);
    }
    check(v==ALL-1&&count==q/2+1);
}
struct Weights{
    Bits x;
    Bits table[2][512];
    void fill(Bits w){
        x=w;
        for(int j=0;j<2;j++){
            table[j][0]=0;
            for(int k=1;k<512;k++){
                int i=__builtin_ctz(k)+9*j+19;
                table[j][k]=table[j][k&(k-1)]^sh(w,i)^sh(w,37-i);
            }
        }
    }
    Bits scale(int a)const{return table[0][a&511]^table[1][a>>9];}
    Bits get(int a,int b)const{return scale(a)^sh(scale(b),18);}
};
struct Line{
    int n,v,r,d;
};
struct Rule{
    int t,n0,v0,nD,vD;
};
struct Exceptional{
    int t;
    Line g,h;
};
struct Word{
    int index,selector,k,mode,m;
    int eq[2][9]{},axis[3];
    using Seven=array<int,7>;
    vector<Seven> desired;
    vector<Bits> reps;
    vector<Rule> regular;
    vector<Exceptional> reduced;
    vector<int> head,next;
    void index_rows(){
        head.assign(q,-1);
        for(int i=0;i<int(reduced.size());i++){
            auto h=reduced[i].h;
            int k=h.d?times(h.r,inv[h.d]):0;
            next.push_back(head[k]);head[k]=i;
        }
    }
    Bits seen=0,candidates=0,allow[38]{};
    Bits x,y,py,pz;
    Weights W;
    bool read(){
        if(!(cin>>index>>selector>>k>>mode>>m))return false;
        for(auto& f:eq)for(int j=0;j<(mode?7:9);j++)check(bool(cin>>f[j]));
        for(int& a:axis)check(bool(cin>>a));
        desired.resize(m);
        for(auto& w:desired){
            for(int& a:w)check(bool(cin>>a));
            allow[w[1]]|=Bits(1)<<w[2];
            for(int j=0;j<7;j++)check((w[j]^desired[0][j])%2==0);
        }
        py=desired[0][1]%2?ALL:0;
        pz=desired[0][3]%2?ALL:0;
        return true;
    }
    void add(Bits h){
        int fixed=0;
        Bits r=h;
        for(int j=0;j<36;j++){
            if(r<h)return;
            if(r==h)fixed++;
            r=sub(r,2);
        }
        check(h==r&&36%fixed==0);
        reps.push_back(h);
        seen+=37*36/fixed;
    }
    void choose(int i,int left,int s,Bits w){
        if(left==1){
            int j=(37-s%37)%37;
            if(j>=i)add(w|(Bits(1)<<j));
            return;
        }
        for(int j=i;j<=37-left;j++)choose(j+1,left-1,s+j,w|(Bits(1)<<j));
    }
    void setup(){
        choose(0,k,0,0);
        Bits c=1;
        for(int i=1;i<=k;i++)c=c*(38-i)/i;
        check(seen==c);
        for(int t=0;t<q;t++){
            int t2=times(t,t);
            auto row=[&](int* e){
                return Line{e[0]*id^e[1]*t^e[2]*t2,e[3]*id^e[4]*t,
                            e[5]*id^e[7]*t^e[8]*t2,e[6]*id};
            };
            Line g=row(eq[0]),h=row(eq[1]);
            if(!g.n)swap(g,h);
            if(g.n){
                int w=inv[g.n];
                g={id,times(w,g.v),times(w,g.r),times(w,g.d)};
                h={0,h.v^times(h.n,g.v),h.r^times(h.n,g.r),h.d^times(h.n,g.d)};
                if(h.v){
                    int a=times(h.r,inv[h.v]),b=times(h.d,inv[h.v]);
                    regular.push_back({t,g.r^times(g.v,a),a,g.d^times(g.v,b),b});
                    continue;
                }
            }else if(!g.v)swap(g,h);
            if(!g.n&&g.v){
                h={0,0,times(h.r,g.v)^times(g.r,h.v),times(h.d,g.v)^times(g.d,h.v)};
            }
            reduced.push_back({t,g,h});
        }
    }
    bool allows(Bits z)const{
        return (allow[pop(z)]>>pop(z^x))&1;
    }
    void finish(Bits v,Bits w){
        Seven u={pop(x),pop(v),pop(v^x),pop(w),pop(w^x),pop(w^v),pop(x^v^w)};
        if(find(desired.begin(),desired.end(),u)!=desired.end()){
            candidates++;
            cout<<"mask "<<index<<" "<<selector<<" "<<k<<" "<<x<<" "<<v<<" "<<w<<"\n";
        }
    }
    void emit(int t,int a,int b){
        Bits w=W.get(a,b);
        if(!mode)finish(y,w^pz);
        else if(allows(w^py))finish(w^py,W.get(times(t,a),times(t,b))^pz);
    }
    bool screen(int t){
        if(mode)return true;
        y=W.scale(t)^py;
        return allows(y);
    }
    void solve(const Rule& r,int D){
        if(!screen(r.t))return;
        int n=r.n0^times(r.nD,D),v=r.v0^times(r.vD,D);
        if(!n){
            if(!v)emit(r.t,0,0);
            return;
        }
        int h=sroot[n];
        Pair p=fiber[times(v,inv[h])];
        if(p.a<0)return;
        int a=times(h,p.a),b=times(h,p.b);
        emit(r.t,a,b);
        if(v)emit(r.t,a^v,b);
    }
    void special(const Exceptional& e,int D){
        Line h=e.h,g=e.g;
        check(!h.n&&!h.v);
        if((h.r^times(h.d,D))||!screen(e.t))return;
        int c=g.r^times(g.d,D);
        if(g.n){
            // N(w)+g.v*Tr(w)=c iff N(w+g.v)=c+g.v^2.
            int r=sroot[c]^g.v;
            if(!r){emit(e.t,g.v,0);return;}
            for(Pair p:units)
                emit(e.t,g.v^times(r,p.a),times(r,p.b));
        }else if(g.v){
            int b=times(times(c,inv[g.v]),recipsigma);
            for(int i=0;i<q;i++)emit(e.t,i,b);
        }else check(c);
    }
    void search(int lo,int hi){
        setup();index_rows();
        check(lo>=0&&lo<hi&&lo<int(reps.size()));
        for(int j=lo;j<min(hi,int(reps.size()));j++){
            Bits w=reps[j];
            if(pop(w)%2)w^=ALL;
            x=w^(desired[0][0]%2?ALL:0);
            check(pop(x)==desired[0][0]);
            W.fill(w);
            int D=inv[half(conv(w,bar(w)))];
            check(D);
            for(auto& r:regular)solve(r,D);
            for(int k:{0,D})for(int i=head[k];i!=-1;i=next[i])special(reduced[i],D);
        }
        cout<<"end "<<index<<" "<<selector<<" "<<k<<" "<<reps.size()<<" "<<seen<<" "
            <<regular.size()<<" "<<reduced.size()<<" "<<candidates<<endl;
    }
};
int main(int argc,char** argv){
    check(argc==1||argc==3);
    int lo=argc==1?0:atoi(argv[1]),hi=argc==1?1000000:atoi(argv[2]);
    init();
    cerr<<"init "<<double(clock())/CLOCKS_PER_SEC<<endl;
    for(;;){
        Word w{};
        if(!w.read())break;
        auto t=clock();w.search(lo,hi);
        cerr<<"test "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    check(cin.eof());
}
