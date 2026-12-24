// Reconstruct signs from two symmetric binary masks and check every candidate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <set>
#include <ctime>
#include <map>
using namespace std;
using U=uint64_t;
using Poly=array<U,6>;
using Row=array<U,3>;
static constexpr int N=333,H=166;
static constexpr U top=(U(1)<<(N-320))-1;
static constexpr U half=(U(1)<<(H+1-128))-1;
static const Poly all={~U(0),~U(0),~U(0),~U(0),~U(0),top};
static inline int pop(U x){return __builtin_popcountll(x);}
#define need(x) do{if(!(x)){cerr<<__LINE__<<" failure "<<#x<<endl;exit(1);}}while(false)
template<size_t n> static inline int get(const array<U,n>& x,int j){return (x[j>>6]>>(j&63))&1;}
template<size_t n> static inline void flip(array<U,n>& x,int j){x[j>>6]^=1ULL<<(j&63);}
template<size_t n> static inline int degree(const array<U,n>& x){
 for(int j=int(n)-1;j>=0;--j)if(x[j])return 64*j+63-__builtin_clzll(x[j]);
 return -1;
}
template<size_t n> static inline void add(array<U,n>& a,const array<U,n>& b){
 for(unsigned j=0;j<n;++j)a[j]^=b[j];
}
static inline void left(Poly& a,const Poly& b,int d){
 int off=d>>6,r=d&63;
 for(int i=off;i<6;i++)a[i]^=b[i-off]<<r;
 if(r)for(int i=off+1;i<6;i++)a[i]^=b[i-off-1]>>(64-r);
}
static inline void rot(Poly& a,const Poly& b,int d){
 left(a,b,d);
 int off=(N-d)>>6,r=(N-d)&63;
 for(int i=off;i<6;i++)a[i-off]^=b[i]>>r;
 if(r)for(int i=off+1;i<6;i++)a[i-off-1]^=b[i]<<(64-r);
 a[5]&=top;
}
struct Linear {
    Row eq[167]{};
    int rhs[167]{};
    int rank=0;
    bool impose(Row v,int b){
       int k;
       while((k=degree(v))>=0){
           if(!get(eq[k],k)){
               eq[k]=v;rhs[k]=b;++rank;return true;
           }
           add(v,eq[k]);b^=rhs[k];
       }
       return !b;
    }
    Row solve(int value)const{
       Row x{};
       for(int i=0;i<=H;i++){
          if(!get(eq[i],i)){
             if(value&1)flip(x,i);
             value>>=1;
          }else{
             auto& v=eq[i];
             if((pop(x[0]&v[0])+pop(x[1]&v[1])+pop(x[2]&v[2])+rhs[i])&1)flip(x,i);
          }
       }
       need(value==0);return x;
    }
};
// The last solve uses all reflected pairs of sites. No individual action is imposed.
struct Summary {
 U patterns=0,gcd=0,counts=0,bad=0,linear=0,assignments=0,balanced=0,solutions=0;
 int free_max=0;
} ans;
static int color[N],theta[N],rep[N];
static void exact(const Row& v){
    ++ans.assignments;
    int x[N],y[N],a=0,b=0;
    for(int i=0;i<N;i++){
        x[i]=theta[i]*(1-2*get(v,rep[i]));
        y[i]=x[i]*(1-2*(color[i]&1));
        a+=x[i];b+=y[i];
    }
    if(a!=1||b!=1)return;
    ++ans.balanced;
    for(int d=1;d<=H;d++){
        int z=0;
        for(int i=0;i<N;i++)z+=x[i]*x[(i+d)%N]+y[i]*y[(i+d)%N];
        need((z+2)%16==0);
        if(z!=-2)return;
    }
    ++ans.solutions;
    cout<<"solution\n";
    for(auto r:{x,y}){
       for(int i=0;i<N;i++)cout<<(r[i]<0?'-':'+');
       cout<<endl;
    }
    exit(9);
}
static void compare(int s,Row a,int b){
    int v=0;
    Row t{};
    for(int i=0;i<N;i++){
        int j=(i+s)%N;
        if(color[i]!=color[j])continue;
        v+=theta[i]*theta[j];
        if(i<(N-j)%N){
            flip(t,rep[i]);flip(t,rep[j]);
        }
    }
    need(t==a&&v==b);
}
static void full(const Poly& D,const Poly& E,U u){
    Poly sign{};
    int n[4]{},first[4]{-1,-1,-1,-1};
    for(int i=0;i<N;i++){
        need(get(E,i)==get(E,(N-i)%N));
        int t=color[i]=get(D,i)+2*get(E,i);
        if(first[t]<0)first[t]=i;
        ++n[t];
        theta[i]=(i>H&&(t==1||t==2))?-1:1;
        if(theta[i]<0)flip(sign,i);
    }
    need(first[0]==0);
    if(n[3]%4){++ans.counts;return;}
    Linear r;
    int c=n[0]%4==3;
    for(int j=0;j<4;j++)if(n[j]){
        Row v{};flip(v,first[j]);need(r.impose(v,j?0:c));
    }
    // Exact sums on the two symmetric supports give two parity tests.
    for(int k:{0,3}){
        Row v{};
        for(int i=1;i<=H;i++)if(color[i]==k)flip(v,i);
        int goal=k==0?((n[0]-1)/2-c)/2:n[3]/4;
        if(!r.impose(v,goal&1)){++ans.counts;return;}
    }
    for(int s=1;s<=H;s++){
        Poly l{},q{},l2{},q2{},a{};
        rot(l,D,s);rot(q,E,s);rot(a,sign,s);
        rot(l2,D,N-s);rot(q2,E,N-s);
        int overlap=0,z=0;
        Row v{};
        for(int j=0;j<6;j++){
            U same=~((D[j]^l[j])|(E[j]^q[j]))&all[j];
            z+=pop(same)-2*pop(same&(sign[j]^a[j]));
            overlap+=pop(D[j]&q[j]);
            if(j<3){
                U other=~((D[j]^l2[j])|(E[j]^q2[j]));
                v[j]=same^other;
            }
        }
        need((overlap&1)&&((z+1)%4==0));
        v[2]&=half;
        // At the center there is only one incident pair of edges.
        if(!color[s])flip(v,0);
        // The edge crossing its own reflection has no sign variable.
        flip(v,(s%2)?(N-s)/2:s/2);
        if(ans.patterns%10007==0)compare(s,v,z);
        if(!r.impose(v,((z+1)/4)&1)){++ans.bad;return;}
    }
    ++ans.linear;
    int f=H+1-r.rank;
    ans.free_max=max(ans.free_max,f);if(f>=28){cerr<<"large "<<u<<" "<<f<<endl;exit(3);}
    for(int j=0;j<(1<<f);j++)exact(r.solve(j));
}


constexpr U J=(U(1)<<37)-1,I=J^1;
constexpr int q=262145;
static U bit(int i){return U(1)<<i;}
static U rol(U x,int i){return ((x<<i)|(x>>(37-i)))&J;}
static int idx(U v){return __builtin_ctzll(v);}
static U mul(U x,U y){U z=0;for(;x;x&=x-1)z^=rol(y,idx(x));return z;}
static U pw(U x,U k){U r=I;for(;k;k>>=1,x=mul(x,x))if(k&1)r=mul(r,x);return r;}
static U inv(U a){U r=0;for(int i=0;i<37;i++)r|=(a>>(37-i)%37&1)<<i;return r;}
static U star[q],sum[q];
static int period[q];
static vector<int> reps;
static U generator(){
    for(int i=1;i<2000;i++){
        U x=pw(2*i+pop(i)%2,q-2);
        need(pw(x,q)==I);
        bool ok=true;
        for(int p:{5,13,37,109})if(pw(x,q/p)==I)ok=false;
        if(ok)return x;
    }
    exit(4);
}
static void init(){
    for(int i=0;i<N;i++)rep[i]=min(i,N-i);
    U w=0,g=generator();
    for(int i=1;i<37;i++)w|=bit(i*i%37);
    need(mul(w,w)==(w^I));
    U x=I,y=I,g1=inv(g);
    for(int i=0;i<q;i++,x=mul(x,g),y=mul(y,g1)){
        U z=mul(w^I,x)^mul(w,y)^I;
        z^=J;need(pop(z)%2==1);
        star[i]=z;
        sum[i]=z^inv(z);
        need((I^mul(w^I,z)^mul(w,inv(z)))==x);
    }
    need(x==I&&y==I);
    for(int i=0;i<q;i++)if(!period[i]){
        int k=i,s=0;
        do{k=(k+k)%q;s++;}while(k!=i);
        do{period[k]=s;k=(k+k)%q;}while(k!=i);
        reps.push_back(i);
    }
    need(reps[0]==0);
    cerr<<"generator "<<g<<" omega "<<w<<" reps "<<reps.size()<<endl;
}
struct Elt {
    U a=0,b=0;
    Elt wt()const{return {b,a^b};}
    Elt wt2()const{return {a^b,a};}
    Elt rot(int i)const{return {rol(a,i),rol(b,i)};}
    void add(Elt x){a^=x.a;b^=x.b;}
    void normalize(U pos){
        if(b&pos)*this=(a&pos)?wt():wt2();
        need((a&pos)&&!(b&pos));
    }
};


struct Mode {
    Elt piv[37]{},ker[37];
    int dim=0;
    inline void eliminate(Elt* rows){
        int depth=0;
        for(int j=0;j<37;j++){
            int c=depth;
            U k=bit(j);
            while(c<37&&!((rows[c].a|rows[c].b)&k))c++;
            if(c==37){
                dim++;
                continue;
            }
            Elt v=rows[c];
            rows[c]=rows[depth];depth++;
            if(v.b&k)v=(v.a&k)?v.wt():v.wt2();
            piv[j]=v;
            U a=v.a,b=v.b,d=a^b;
            for(int i=depth;i<37;i++){
                auto& x=rows[i];
                U m= -((x.a>>j)&1),n= -((x.b>>j)&1);
                x.a^=(m&a)^(n&b);
                x.b^=(m&b)^(n&d);
            }
        }
    }
    inline Elt solve(U free)const{
        Elt v{free,0};
        for(int i=36;i>=0;i--){
            U m=piv[i].a,n=piv[i].b;
            U x=(v.a&m)^(v.b&n),y=(v.a&n)^(v.b&(m^n));
            v.a|=U(__builtin_parityll(x))<<i;
            v.b|=U(__builtin_parityll(y))<<i;
        }
        return v;
    }
    void finish(){
        if(!dim)return;
        int n=0;
        for(int i=0;i<37;i++)if(!piv[i].a)ker[n++]=solve(bit(i));
        need(n==dim);
    }
    bool density(int k,Elt v,int lo,int hi)const{
        if(!k){int w=167-4*pop(v.a|v.b);return lo<=w&&w<=hi;}
        auto t=ker[--k];
        if(density(k,v,lo,hi))return true;
        if(!v.a&&!v.b)return density(k,t,lo,hi);
        v.add(t);if(density(k,v,lo,hi))return true;
        v.add(t.wt());if(density(k,v,lo,hi))return true;
        v.add(t);return density(k,v,lo,hi);
    }
};
static int check(U a,U b,U br,U c,U cr,Mode& m){
    U h=b^br,k=c^cr;
    U r0=a^(b|br),r1=br&~b,r3=a^(b&br);
    // Reversed entries of f_c with constants r0,b&~br,br&~b,r3, imaginary part h on 10/01.
    U loc=~k&J,u00=loc&~c,u11=c&cr,u10=c&~cr,u01=cr&~c;
    Elt rows[37];
    for(int i=0,j=0;i<37;i++,j=(j+18)%37){
        Elt z;
        z.a=(rol(r0,i)&u00)|(rol(b&~br,i)&u10)|(rol(r1,i)&u01)|(rol(r3,i)&u11);
        z.b=rol(h,i)&k;
        z.a^=bit(j);z.b^=bit(j);
        rows[i]=z;
    }
    m.eliminate(rows);m.finish();
    return m.dim;
}
static void words(U a,U b,U br,U c,U cr,Poly& d,Poly& e){
    U arr[]={a,c,cr,b,c,cr,br,c,cr};
    for(int j=0;j<N;j++){
        if(arr[j%9]>>(j%37)&1)flip(d,j);
        if(arr[(N-j)%9]>>(j%37)&1)flip(e,j);
    }
    need(!get(d,0)&&!get(e,0));
    Poly z{};
    for(int i=0;i<N;i++)if(get(d,i)){Poly r{};rot(r,e,i);add(z,r);}
    flip(z,0);need(z==all);
}
static bool verifyE(const Poly&d,const Poly&e,const Elt&v){
    int x[N]{},c[N]{};
    for(int i=0;i<N;i++){
        int r=i%9;x[i]=0;
        if(r%3==1){
            int j=i%37;
            x[i]=(r==1?(v.a>>j):(r==4?(v.b>>j):0))&1;
            x[i]=(x[i]^(((v.a^v.b)>>j)&1));
            x[(N-i)%N]=x[i];
        }
        c[i]=get(d,i)+2*get(e,i);
    }
    for(int i=0;i<N;i++)if(i%3==2)x[i]=x[N-i];
    for(int i=1;i<N;i++){
        int z=x[(N+i)*167%N];
        for(int j=0;j<N;j++)if(c[j]==c[(N+i-j)%N])z^=x[j];
        if(z&1){cerr<<"bad at "<<i<<" "<<v.a<<" "<<v.b<<endl;return false;}
    }
    return true;
}

constexpr U H19=(U(1)<<19)-1;
static U rev37(U w){
#if defined(__clang__)
    return ((__builtin_bitreverse64(w)>>26)&J) | (w&1);
#else
    return inv(w);
#endif
}
struct Bits { U x,y; };
struct Average {
    Bits rows[100],piv[101]{};
    int n=0,dim=0;
    static constexpr U flag=U(1)<<37;
    inline void addrow(U a,U b,U c,int t){
        rows[n++]={a|(b<<19),c|(U(t&1)<<37)};
    }
    inline bool solve(){
        int depth=0;
        for(int j=0;j<101;j++){
            if(j==56)j=64;
            int i=depth;
            U m=bit(j&63);
            if(j<64){
                while(i<n&&!(rows[i].x&m))i++;
            }else{
                while(i<n&&!(rows[i].y&m))i++;
            }
            if(i==n){dim++;continue;}
            Bits v=rows[i];piv[j]=v;
            rows[i]=rows[depth++];
            int pos=j&63;
            if(j<64){
                for(int l=depth;l<n;l++){
                    U z= -((rows[l].x>>pos)&1);
                    rows[l].x^=v.x&z;
                    rows[l].y^=v.y&z;
                }
            }else{
                for(int l=depth;l<n;l++){
                    U z= -((rows[l].y>>pos)&1);
                    rows[l].y^=v.y&z;
                }
            }
        }
        need(dim+depth==93);
        for(int k=depth;k<n;k++){
            need(!rows[k].x&&!(rows[k].y&J));
            if(rows[k].y)return false;
        }
        return true;
    }
    inline Bits solution(int i)const{
        Bits u{0,flag};
        for(int k=100;k>=0;k--){
            if(k==63)k=55;
            int j;
            if(piv[k].x|piv[k].y)j=__builtin_parityll((u.x&piv[k].x)^(u.y&piv[k].y));
            else{j=i&1;i>>=1;}
            if(j)(k>=64?u.y:u.x)|=bit(k&63);
        }
        need(i==0);
        u.y^=flag;return u;
    }
};
struct Input {
    U f[9];
    U a,b,br,c,cr;
    Input(U a,U b,U br,U c,U cr):f{a,c,cr,b,c,cr,br,c,cr},a(a),b(b),br(br),c(c),cr(cr){}
    int rhsHalf;
    template<int r>
    inline void eqs(Average& v){
        for(int j=(r==0);j<(r==0?19:37);j++){
            U l[9],s[9];
            for(int i:{0,1,2,3,6}){
                l[i]=rol(f[i],j);
                s[i]=rol(f[i],37-j);
            }
            for(int i:{4,5,7,8}){l[i]=l[i%3];s[i]=s[i%3];}
            int dot;
            if(r==0)dot=pop(a&l[0])+pop(b&l[6])+pop(br&l[3])+3*(pop(c&l[2])+pop(cr&l[1]));
            if(r==3)dot=pop(a&l[3])+pop(b&l[0])+pop(br&l[6])+3*(pop(c&l[2])+pop(cr&l[1]));
            if(r==1)dot=pop(a&l[1])+pop(b&l[1])+pop(br&l[1])+pop(c&l[0])+pop(c&l[3])+pop(c&l[6])+3*pop(cr&l[2]);
            need(dot&1);
            auto eq=[](U x,U y,U g,U h){return J^((x^g)|(y^h));};
            auto p=[&](U x,U y,int i){int t=(9+i-r)%9;return eq(x,y,l[t],l[(9-t)%9]);};
            auto m=[&](U x,U y,int i){int t=(i+r)%9;return eq(x,y,s[t],s[(9-t)%9]);};
            U z=p(a,a,0);
            U h=m(b,br,3),k=m(c,cr,1);
            U x=((z^rev37(z))&H19)|(z&1),y=p(b,br,3)^h,w=p(c,cr,1)^k;
            if(r==1)w^=p(c,cr,4)^p(c,cr,7);
            int rhs=rhsHalf^(dot>>1)^pop((h&(b^br))^(k&(c^cr)));
            int e=18*j%37;
            if(r==0)x^=bit(min(e,37-e));
            if(r==3){y^=bit(e);rhs^=(b^br)>>e&1;}
            if(r==1){w^=bit(e);rhs^=(c^cr)>>e&1;}
            v.addrow(x,y,w,rhs);
        }
    }
    bool fixed(Average&v){
        int u=pop(a)+2*pop(b|br)+6*pop(c|cr);
        need(!(u&1));rhsHalf=u/2;
        int t=(333-u)%4==3;
        v.addrow(1,0,0,t);
        for(int k=0;k<4;k++){
            U mask1=(k&1)?0:J,mask2=(k&2)?0:J;
            U x=(a^mask1)&(a^mask2)&H19&~U(1);
            U y=(b^mask1)&(br^mask2);
            U z=(c^mask1)&(cr^mask2);
            if(k==0||k==3){
                int rhs=pop(x)+pop(y)+3*pop(z)-(k?0:t);
                need(!(rhs&1));
                v.addrow(x,y,z,rhs/2);
            }
            if(!k)continue;
            if(x)v.addrow(x&-x,0,0,0);
            else if(y)v.addrow(0,y&-y,0,0);
            else if(z)v.addrow(0,0,z&-z,0);
        }
        eqs<0>(v);eqs<3>(v);eqs<1>(v);
        need(v.n<=98);
        return v.solve();
    }
};

struct Stats {
    U masks=0,mode[10]{},passed=0,fixed=0,dim=0,assign=0,balanced=0,lag=0,tests=0,h1=0,h2=0;
    void output(int lo,int hi){
        cout<<"record "<<lo<<" "<<hi<<" "<<masks;
        for(int k=0;k<10;k++)cout<<" "<<mode[k];
        cout<<" "<<passed<<" "<<fixed<<" "<<dim<<" "<<assign<<" "<<balanced<<" "<<lag<<" "<<tests<<" "<<h1<<" "<<h2<<" 0"<<endl;
    }
};
static int mixed(U* p){return pop((p[0]^p[3])|(p[0]^p[6]));}
static void actual(U*p,U*q,Stats& out,bool control){
    int x=0,y=0;
    for(int i=0;i<9;i++){x+=pop(p[i]);y+=pop(q[i]);}
    if(x!=166||y!=166)return;
    ++out.balanced;
    if(mixed(p)+mixed(q)+2*(pop((p[1]^p[4])|(p[1]^p[7]))+pop((q[1]^q[4])|(q[1]^q[7])))!=167)return;
    out.lag++;
    for(int k=1;k<=166;k++){
        int z=0;
        for(int i=0;i<9;i++){
            int l=(i+k)%9,j=k%37;
            z+=pop(p[l]&rol(p[i],j))+pop(q[l]&rol(q[i],j));
        }
        if(control)need((z-165)%4==0);
        if(z!=165){out.tests+=k;return;}
    }
    cout<<"solution"<<endl;
    for(auto w:{p,q}){
        for(int i=0;i<333;i++)cout<<((w[i%9]>>(i%37)&1)?'-':'+');
        cout<<endl;
    }
    exit(9);
}
static void visit(const Input& x,const Average& v,const Mode& m,Stats& out,bool control){
    int d=v.dim+2*m.dim;
    need(d<28);
    out.fixed++;
    out.dim=max(out.dim,U(d));out.assign+=bit(d);
    for(int i=0;i<(1<<v.dim);i++){
        auto u=v.solution(i);
        U p[9],q[9],a=u.x&H19;
        p[0]=a|rev37(a);p[3]=u.x>>19;p[6]=rev37(p[3])^x.b^x.br;
        for(int s=0;s<(1<<(2*m.dim));s++){
            Elt e{};
            for(int j=0;j<m.dim;j++){
                int c=s>>(2*j)&3;
                Elt z=m.ker[j];
                if(c)e.add(c==1?z:c==2?z.wt():z.wt2());
            }
            p[1]=u.y^e.b;p[4]=u.y^e.a;p[7]=u.y^e.a^e.b;
            for(int r:{1,4,7})p[9-r]=rev37(p[r])^x.c^x.cr;
            for(int r=0;r<9;r++)q[r]=p[r]^x.f[r];
            if(control){
                for(int r=0;r<9;r++){
                    need((p[r]^rev37(p[(9-r)%9]))==(x.f[r]^x.f[(9-r)%9]));
                    need(p[r]<=J&&q[r]<=J);
                }
                for(int k=1;k<=166;k++){
                    int z=0;
                    for(int r=0;r<9;r++){
                        int l=(r+k)%9,j=k%37;
                        z+=pop(p[l]^rol(p[r],j))+pop(q[l]^rol(q[r],j));
                    }
                    need((z-334)%8==0);
                }
            }
            actual(p,q,out,control);
        }
    }
}
static bool valid(U a,U b,U br,const Mode& m){
    if(!m.dim)return false;
    int t=pop(b^br)/2,h=pop((a^b)&~(b^br)&I)/2;
    int lo=(b&1)+3*t+2*h;
    int hi=74-int(b&1)-t;
    return m.density(m.dim,{},lo,hi);
}
static void run(int low,int high,bool ctrl){
    need(low>=0&&high>low&&high<=int(reps.size()));
    auto tm=clock();
    ans=Summary{};
    Stats out,proof;
    for(int k=low;k<high;k++){
        int i=reps[k];U c=star[i],cr=c^sum[i];
        int l=period[i];
        for(int j=0;j<q;j++){
            if(l<36){
                if(lcm(l,period[j])<36)continue;
                bool good=true;
                for(int h=l;h<36;h+=l)if((bit(h)*j)%q<=U(j))good=false;
                if(!good)continue;
            }
            U b=star[j]^sum[i],br=b^sum[j],a=I^sum[i]^sum[j];
            Input x(a,b,br,c,cr);
            Mode m;
            int z=check(a,b,br,c,cr,m);
            need(z<10);
            out.mode[z]++;out.masks++;
            U tag=a*U(1000003)+U(1000000007)*b+c;
            out.h1+=tag;out.h2+=tag*tag;
            bool pass=valid(a,b,br,m);
            out.passed+=pass;
            bool verify=ctrl&&(out.masks<=5000||((j+7)%331==0));
            if(!pass&&!verify)continue;
            Average v;
            bool fc=x.fixed(v);
            if(verify){
                Poly d{},e{};
                words(a,b,br,c,cr,d,e);
                if(out.masks<100)for(int l=0;l<z;l++)need(verifyE(d,e,m.ker[l]));
                ++ans.patterns;
                U s=ans.linear;
                full(d,e,j);
                need((ans.linear>s)==fc);
                if(fc){
                    U h=proof.lag;
                    visit(x,v,m,proof,true);
                    if(proof.lag>h)need(pass);
                    need(proof.assign==ans.assignments&&proof.balanced==ans.balanced&&proof.dim==U(ans.free_max));
                }
            }
            if(pass&&fc)visit(x,v,m,out,false);
        }
    }
    out.output(low,high);
    cerr<<"time "<<low<<" "<<high<<" "<<double(clock()-tm)/CLOCKS_PER_SEC;
    if(ctrl)cerr<<" direct "<<ans.patterns<<" "<<ans.linear<<" "<<ans.assignments<<" "<<ans.balanced<<" "<<proof.lag;
    cerr<<endl;
}
int main(int argc,char**){
    ios::sync_with_stdio(false);
    init();
    cout<<"catalogue "<<q<<" "<<reps.size()<<endl;
    int lo,hi;while(cin>>lo>>hi)run(lo,hi,argc>1);
    need(cin.eof());
}
