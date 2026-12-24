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
static void need(bool b){if(!b){cerr<<"binary rank test failed\n";abort();}}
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
static bool directSolve=false;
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
        if((directSolve?ans.patterns:ans.linear)%10007==0)compare(s,v,z);
        if(!r.impose(v,((z+1)/4)&1)){++ans.bad;return;}
    }
    ++ans.linear;
    int f=H+1-r.rank;
    ans.free_max=max(ans.free_max,f);if(f>=28){cerr<<"large "<<u<<" "<<f<<endl;exit(3);}
    for(int j=0;j<(1<<f);j++)exact(r.solve(j));
}


static int idx(U x){return __builtin_ctzll(x);}
static U bit(int t){return U(1)<<t;}
constexpr int maxB=34;
static int n,g,cl[N];
static vector<int> orbs[maxB],negpart[maxB],units;
static U one,high,oddHalf;
static U mul0[maxB][maxB],mul1[maxB][maxB],anti[maxB][maxB],sqbit[maxB],antisq[maxB];
static U perm[18][maxB];
static int negof[N],size2[maxB];
// H is generated by K and negation, with a coordinate reflection for kinds 0,1,2.
static void make(int kind){
    g=kind;
    for(int j=0;j<N;j++)rep[j]=min(j,N-j);
    set<int> K{1};
    for(int i=0;i<9;i++)for(int j=0;j<(g==3?3:1);j++){
        int u=1;for(int k=0;k<i;k++)u=u*(g==3?112:10+111*g)%N;
        for(int k=0;k<j;k++)u=u*10%N;
        K.insert(u);
    }
    need(int(K.size())==(g==3?9:3));
    set<int> group;
    for(int i:K)for(int k=0;k<(g==3?1:2);k++){
        int j=k?260*i%N:i;
        group.insert(j);group.insert(N-j);
    }
    need(int(group.size())==(g==3?18:12));
    fill(cl,cl+N,-1);
    for(int j=1;j<N;j++)if(cl[j]<0){
        set<int> o;
        for(int u:group)o.insert(j*u%N);
        need(*o.begin()==j&&n<maxB);
        for(int i:o){cl[i]=n;orbs[n].push_back(i);}
        for(int i:o)if(i<=H){
            int lab=i;
            for(int u:K)lab=min(lab,rep[i*u%N]);
            bool np=false;
            for(int u:K)if(lab*u%N==i)np=true;
            negpart[n].push_back(np?N-i:i);
        }
        for(int i:negpart[n])negof[i]=1;
        size2[n]=int(negpart[n].size());
        if(size2[n]&1)oddHalf|=bit(n);
        if((j%3==0&&j%9&&j%37)^(g==3&&j%37))high|=bit(n);
        if(gcd(j,N)==1)units.push_back(j);
        n++;
    }
    one=bit(n)-1;
    need(n==(g==0?34:32));
    need(units.size()==(g==3?12:18));
    for(int t=0;t<int(units.size());t++)for(int i=0;i<n;i++)perm[t][i]=bit(cl[units[t]*orbs[i][0]%N]);
    for(int i=0;i<n;i++){
        int r=orbs[i][0];
        sqbit[i]=bit(cl[2*r%N]);
        for(int x:negpart[i])if((2*x)%N==orbs[cl[2*r%N]][0])antisq[i]|=sqbit[i];
        for(int j=0;j<n;j++)for(int k=0;k<n;k++){
            int t=orbs[k][0],z=0,y=0;
            for(int u:orbs[i]){
                if(cl[(N+t-u)%N]==j){++z;y+=negof[u];}
            }
            if(z&1)mul0[i][j]|=bit(k);
            if(z&2)mul1[i][j]|=bit(k);
            if(y&1)anti[i][j]|=bit(k);
        }
        need(mul0[i][i]==sqbit[i]);
    }
}
static U transform(U x,int j){
    U y=0;for(;x;x&=x-1)y|=perm[j][idx(x)];return y;
}
static U product(U a,U b){
    U s=0;
    for(;a;a&=a-1){
        auto r=mul0[idx(a)];
        for(U x=b;x;x&=x-1)s^=r[idx(x)];
    }
    return s;
}
static Poly unpack(U a){
    Poly z{};
    for(;a;a&=a-1)for(int j:orbs[idx(a)])flip(z,j);
    return z;
}
struct Matrix{
    U map[40]{};
    bool put(U r){
        while(r){
            int i=idx(r);
            if(!map[i]){map[i]=r;return true;}
            r^=map[i];
        }
        return false;
    }
};
struct Pair{U d,e;};
static vector<Pair> invertible(U sector,int dim){
    need(product(sector,sector)==sector);
    Matrix span;
    vector<U> B;
    for(int j=0;j<n;j++){
        U x=product(sector,bit(j));
        if(span.put(x))B.push_back(x);
    }
    need(int(B.size())==dim);
    U table[20][20]{},col[20]{};
    for(int i=0;i<dim;i++)for(int j=0;j<dim;j++)table[i][j]=product(B[i],B[j]);
    vector<Pair> out;
    U u=0;
    for(int v=1;v<1<<dim;v++){
        int k=idx(v);u^=B[k];
        U basis[maxB]{},source[maxB]{};
        int r=0;
        for(int j=0;j<dim;j++){
            U x=col[j]^=table[k][j],y=B[j];
            while(x){
                int h=idx(x);
                if(!basis[h]){basis[h]=x;source[h]=y;r++;break;}
                x^=basis[h];y^=source[h];
            }
        }
        if(r!=dim)continue;
        U target=sector,e=0;
        while(target){int i=idx(target);need(basis[i]);target^=basis[i];e^=source[i];}
        need(product(u,e)==sector);
        out.push_back({u,e});
    }
    sort(out.begin(),out.end(),[](auto a,auto b){return a.d<b.d;});
    return out;
}
struct Rep{
    Pair x;vector<int> stabilizer;
};
static vector<Rep> Uset;
static vector<Pair> Lset;
static void init(){
    auto X=invertible(high,18);
    Lset=invertible(high^one,n-18);
    for(auto a:X){
        bool least=true;
        vector<int> stab;
        for(int j=0;j<2*int(units.size())&&least;j++){
            auto v=transform(j%2?a.e:a.d,j/2);
            if(v<a.d)least=false;
            if(j&&v==a.d)stab.push_back(j);
        }
        if(least)Uset.push_back({a,stab});
    }
    cout<<"catalogue "<<g<<" "<<n<<" "<<X.size()<<" "<<Lset.size()<<" "<<Uset.size()<<endl;
    need(U(X.size())*Lset.size()==array<U,4>{6947055801ULL,1040445567ULL,1040445567ULL,1056448575ULL}[g]);
}
struct T2{U l,h;};
static inline void combine(T2& s,T2 t){
    s.h^=t.h^(s.l&t.l);s.l^=t.l;
}
static T2 convolution[maxB][5][256];
static U baseline[maxB][5][256];
static int halves[5][256];
static void prepare(){
    for(int j=0;j<5;j++)for(int v=1;v<256;v++){
        int w=v&(v-1),u=8*j+idx(v);
        if(u>=n)continue;
        halves[j][v]=halves[j][w]+size2[u];
        for(int i=0;i<n;i++){
            auto &y=convolution[i][j][v];
            y=convolution[i][j][w];combine(y,{mul0[i][u],mul1[i][u]});
            baseline[i][j][v]=baseline[i][j][w]^anti[i][u];
        }
    }
}
static inline int sizepos(U x){
    int t=0;for(int j=0;j<(n+7)/8;j++,x>>=8)t+=halves[j][x&255];return t;
}
template<int chunks> static U overlap(U d,U e){
    T2 out{};U original=d;
    while(d){
        auto b=convolution[idx(d)];
        for(int j=0;j<chunks;j++)combine(out,b[j][e>>(8*j)&255]);
        d&=d-1;
    }
    need(out.l==one);
    return out.h^((pop((original|e)&oddHalf)&1)?one:0);
}
template<int chunks> static inline U column(int i,U c){
    U v=sqbit[i];
    for(int j=0;j<chunks;j++)v^=convolution[i][j][c>>(8*j)&255].l;
    return v;
}
template<int chunks> static inline U initial(int i,U c){
    U v=antisq[i];
    for(int j=0;j<chunks;j++)v^=baseline[i][j][c>>(8*j)&255];
    return v;
}
static U cnt[16];
static U lohash,hihash;
static void mark(U d,U e){
    U v=d*6364136223846793005ULL+e;
    lohash+=v;hihash+=v*v;
    if((cnt[0]&8191)==1)need(product(d,e)==one);
}
// Odd average for the order-18 action.
static bool invariant(U d,U e){
    ++cnt[0];mark(d,e);
    U colors[4]={one^(d|e),d&~e,e&~d,d&e};
    int n3=sizepos(colors[3]);if(n3&1)return false;
    cnt[1]++;
    int n0=sizepos(colors[0]),c=n0&1;
    U rhs=overlap<4>(d,e)^(c?colors[0]:0);
    rhs|=U(n0/2&1)<<n;
    rhs|=U(n3/2&1)<<(n+1);
    Matrix span;
    for(int k=0;k<4;k++){
        U v=colors[k];
        if(!v)continue;
        int fix=k?idx(v):-1;
        for(U s=v;s;s&=s-1){
            int i=idx(s);
            if(k==1||k==2)rhs^=initial<4>(i,v);
            if(i==fix)continue;
            U a=column<4>(i,v);
            if(!k)a^=bit(i)|bit(n);
            if(k==3)a^=bit(n+1);
            span.put(a);
        }
    }
    if(span.put(rhs))return false;
    cnt[2]++;return true;
}
// The second affine constraint uses addition of the image under r -> -r.
// After averaging over the group of order three, the sum of the two
// binary words is constant on all group orbits.
static U interior,axis,twist;
static U moveX[maxB][5][256],moveS[maxB];
static void splitting(){
    for(int i=0;i<n;i++){
        int k=orbs[i][0];
        if(k%37==0){axis|=bit(i);continue;}
        if(k%9==0)continue;
        interior|=bit(i);
        int a=260*k%N;
        need(size2[i]==6&&cl[a]==i);
        if(negof[a])twist|=bit(i);
        int orb[6];
        for(int h=0;h<3;h++){
            orb[2*h]=a;orb[2*h+1]=N-a;
            a=a*(10+111*g)%N;
        }
        U pair[maxB]{};
        for(int j=0;j<n;j++)for(int v:orb){
            int s=orbs[j][0],t=cl[(N+s-v)%N];
            if(t>=0)pair[t]^=bit(j);
            if(s==2*v%N)moveS[i]^=bit(j);
        }
        for(int j=0;j<5;j++)for(int v=1;v<256;v++){
            int h=8*j+idx(v);
            if(h<n)moveX[i][j][v]=moveX[i][j][v&(v-1)]^pair[h];
        }
    }
    need(pop(interior)==24&&oddHalf==(one^interior));
}
struct Solve{
    U Y[36]{},origin[36],nulls[24];
    int f=0;
    void push(U v,U t){
        while(v){
            int j=idx(v);
            if(!Y[j]){Y[j]=v;origin[j]=t;return;}
            v^=Y[j];t^=origin[j];
        }
        nulls[f++]=t;
    }
    bool take(U v,U& t){
        t=0;
        while(v){int j=idx(v);if(!Y[j])return false;v^=Y[j];t^=origin[j];}
        return true;
    }
};
template<int c>static inline U effect(U v,const U cls[]){
    U z=0;
    for(U w=v;w;w&=w-1){
        int i=idx(w);
        z^=moveS[i];
        for(int j=0;j<c;j++)z^=moveX[i][j][cls[i]>>(8*j)&255];
    }
    return z^(U(pop(v&cls[n])&1)<<n)^(U(pop(v&cls[n+1])&1)<<(n+1));
}
template<int chunks>static bool test12(U d,U e){
    ++cnt[0];mark(d,e);
    U cols[4]={one^(d|e),d&~e,e&~d,d&e};
    int n3=sizepos(cols[3]);if(n3&1)return false;
    cnt[1]++;
    U z=0,classes[36],L[34];classes[n]=cols[0];classes[n+1]=cols[3];
    U flip0=(d^e)&axis;
    for(int k=0;k<4;k++)for(U w=cols[k];w;w&=w-1){
        int i=idx(w);
        classes[i]=cols[k];
        L[i]=column<chunks>(i,cols[k])^(!k?bit(i):0);
        if(flip0>>i&1)z^=L[i];
    }
    Solve t;
    for(U w=interior;w;w&=w-1)t.push(L[idx(w)],w&-w);
    U v;
    if(!t.take(z,v))return false;
    cnt[3]++;cnt[4]+=t.f>0;
    U rhs=overlap<chunks>(d,e);
    int n0=sizepos(cols[0]);
    if(n0&1)rhs^=cols[0];
    rhs^=U(n0/2&1)<<n;
    rhs^=U(n3/2&1)<<(n+1);
    for(U w=d^e;w;w&=w-1)rhs^=initial<chunks>(idx(w),classes[idx(w)]);
    rhs^=effect<chunks>(v^(twist&(d^e)),classes);
    Matrix span;
    for(int k=0;k<4;k++){
        U w=cols[k];if(k&&w)w&=w-1;
        for(;w;w&=w-1){
            int i=idx(w);U l=L[i];
            if(oddHalf>>i&1){
                if(k==0)l^=bit(n);
                if(k==3)l^=bit(n+1);
            }
            span.put(l);
        }
    }
    for(int i=0;i<t.f;i++)span.put(effect<chunks>(t.nulls[i],classes));
    if(span.put(rhs))return false;
    cnt[2]++;return true;
}
static void each(U d,U e){
    bool ok=g==3?invariant(d,e):g?test12<4>(d,e):test12<5>(d,e);
    if(!ok)return;
    full(unpack(d),unpack(e),d);
}
static void batch(int a,int b){
    fill(cnt,cnt+16,0);
    lohash=hihash=0;ans=Summary{};
    need(a>=0&&a<b&&b<=int(Uset.size()));
    auto t=clock();
    for(int i=a;i<b;i++){
        auto& r=Uset[i];
        for(auto y:Lset){
            bool least=true;
            for(int j:r.stabilizer)if(transform(j&1?y.e:y.d,j/2)<y.d){least=false;break;}
            if(!least)continue;
            auto d=r.x.d^y.d,e=r.x.e^y.e;
            each(d,e);
        }
    }
    cout<<"interval "<<g<<" "<<a<<" "<<b;
    for(int j=0;j<8;j++)cout<<" "<<cnt[j];
    cout<<" "<<lohash<<" "<<hihash<<" "<<ans.counts<<" "<<ans.bad<<" "<<ans.linear<<" "<<ans.free_max<<" "<<ans.assignments<<" "<<ans.balanced<<" "<<ans.solutions<<endl;
    cerr<<"time "<<a<<" "<<b<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
}
// The three binary coordinates over 37 correspond to orders 1, 9 and 3 on the first axis.
// A bit at i marks both signs of 2^i modulo 37. Rotation by 9 exchanges the masks.
static constexpr U ones37=(U(1)<<37)-1;
static int code37[N];
static vector<U> names37,first37;
static Poly sets37[3][513][2],base37;
static U rotate18(U x,int i){return ((x<<i)|(x>>(18-i)))&262143;}
static U cyclic(U x,int i){return ((x<<i)|(x>>(37-i)))&ones37;}
static U box37(U x){
    U y=0;
    for(int i=0,j=1;i<18;i++,j=j*2%37)if(x>>i&1)y|=(U(1)<<j)|(U(1)<<(37-j));
    return y;
}
static U dot37(U x,U y){
    U z=0;
    for(;x;x&=x-1)z^=cyclic(y,__builtin_ctzll(x));
    return z;
}
static void catalogue37(){
    for(int r=0;r<N;r++){
        rep[r]=min(r,N-r);
        if(r%9)flip(base37,r);
        if(r%37)for(int i=0,j=1;i<18;i++,j=j*2%37)
            if(r%37==j||r%37==37-j)code37[r]=i;
    }
    int short37=0;
    for(U x=0;x<(1<<18);x++){
        U a=box37(x),b=box37(rotate18(x,9));
        if(dot37(a,b)!=(ones37^1))continue;
        int id=int(names37.size());need(id<513);
        names37.push_back(x);
        bool least=true;for(int i=1;i<18;i++)if(rotate18(x,i)<x)least=false;
        if(least)first37.push_back(id);
        if(rotate18(x,6)==x)short37++;
        for(int r=1;r<N;r++)if(r%37)for(int t:{0,1}){
            if(!(rotate18(x,t*9)>>code37[r]&1))continue;
            flip(sets37[0][id][t],r);
            if(r%3==0&&r%9)flip(sets37[1][id][t],r);
            if(r%3)flip(sets37[2][id][t],r);
        }
    }
    need(names37.size()==513&&first37.size()==31&&short37==9);
    cout<<"catalogue 4 56 "<<names37.size()*names37.size()<<" "<<names37.size()<<" "<<first37.size()*names37.size()<<endl;
}
static void run37(int lo,int hi){
    need(0<=lo&&lo<hi&&hi<=15903);
    U hash=0,sqhash=0;
    ans=Summary{};
    auto tm=clock();
    for(int t=lo;t<hi;t++){
        int i=int(first37[t/513]),j=t%513;
        U x=names37[i],y=names37[j];
        vector<int> keep;
        bool ok=true;
        for(int u=1;u<18;u++)if(rotate18(x,u)==x){
            U q=rotate18(y,u);
            if(q<y){ok=false;break;}
            if(q==y)keep.push_back(u);
        }
        if(!ok)continue;
        for(int k=0;k<513;k++){
            U z=names37[k];
            bool best=true;
            for(int u:keep)if(rotate18(z,u)<=z){best=false;break;}
            if(!best)continue;
            U key=(x<<36)|(y<<18)|z;
            hash+=key;sqhash+=key*key;
            Poly masks[2];
            for(int a:{0,1}){
                masks[a]=base37;
                add(masks[a],sets37[0][i][a]);
                add(masks[a],sets37[1][j][a]);
                add(masks[a],sets37[2][k][a]);
            }
            if(!(ans.patterns%65536)){
                Poly h{};
                for(int r=0;r<N;r++){
                    need(get(masks[0],r)==get(masks[1],31*r%N));
                    if(get(masks[1],r))rot(h,masks[0],r);
                }
                flip(h,0);need(h==all);
            }
            ans.patterns++;
            full(masks[0],masks[1],key);
        }
    }
    need(ans.counts+ans.bad+ans.linear==ans.patterns);
    cout<<"interval 4 "<<lo<<" "<<hi<<" "<<ans.patterns<<" "<<ans.patterns-ans.counts<<" "
        <<ans.linear<<" 0 0 0 0 0 "<<hash<<" "<<sqhash<<" 0 0 "<<ans.linear<<" "<<ans.free_max<<" "
        <<ans.assignments<<" "<<ans.balanced<<" "<<ans.solutions<<endl;
    cerr<<"time "<<lo<<" "<<hi<<" "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
}
// Three actions with an order-three projection at 37 and an axis
// reflection carrying the disagreement mask to its inverse.
namespace graphExchange {
constexpr int cap=58;
int dim,orbit[N],powerGroup,op[36],inverseMap;
vector<int> fibers[cap];
U table[cap][cap],decode[36][8][256],one,upper,lower,axes;
vector<U> hiList,loList;
int first(U x){return __builtin_ctzll(x);}
U flag(int i){return U(1)<<i;}
static U permute(U x,int i){
    U y=0;
    for(int j=0;j<8;j++,x>>=8)y|=decode[i][j][x&255];
    return y;
}
static void setup(int kind){
    powerGroup=kind;
    int t=10+111*(kind-5);
    need(t*t%N*t%N==1);
    for(int i=0;i<N;i++){rep[i]=min(i,N-i);orbit[i]=-1;}
    int units=0;
    for(int i=1;i<N;i++)if(orbit[i]<0){
        need(dim<cap);
        set<int> row;
        for(int r=0,x=i;r<3;r++,x=x*t%N){
            row.insert(x);row.insert(N-x);
        }
        for(int x:row){need(orbit[x]<0);orbit[x]=dim;fibers[dim].push_back(x);}
        if(gcd(i,N)==1){need(units<36);op[units++]=i;}
        if((i%111==0)^(i%9==0)^(i%3==0))upper|=flag(dim);
        if((i%111==0)^(i%37==0)^(i%3==0)^true)lower|=flag(dim);
        dim++;
    }
    need(dim==(kind==5?58:56)&&units==36);
    for(int t=0;t<36;t++){
        if(orbit[op[t]]==orbit[260])inverseMap=t;
        for(int k=0;k<dim;k++){
            int j=orbit[op[t]*fibers[k][0]%N];
            for(int z=0;z<256;z++)if(z>>(k%8)&1)decode[t][k/8][z]|=flag(j);
        }
    }
    need(inverseMap&&op[0]==1);
    one=flag(dim)-1;axes=one^upper^lower;
    for(int i=0;i<dim;i++)for(int j=0;j<dim;j++)for(int x:fibers[i]){
        int v=orbit[(N+fibers[j][0]-x)%N];
        if(v>=0)table[i][v]^=flag(j);
    }
}
static U product(U x,U y){
    U v=0;
    for(;x;x&=x-1){
        auto t=table[first(x)];
        for(U s=y;s;s&=s-1)v^=t[first(s)];
    }
    return v;
}
static vector<U> torus(U id,int f,int count){
    need(product(id,id)==id&&permute(id,inverseMap)==id);
    vector<U> values{id};set<U> known{id};
    U seed=2245;
    for(int r=0;int(values.size())<count;r++){
        need(r<dim+256);seed=6364136223846793005ULL*seed+1;
        U a=product(id,(r<dim?flag(r):seed&one)),g=a;
        for(int i=1;i<f;i++)g=product(product(g,g),a);
        if(product(g,permute(g,inverseMap))!=id||known.count(g))continue;
        const int n=values.size();
        U mult[8][256]{};
        for(int i=0;i<dim;i++){
            U col=product(flag(i),g);
            for(int j=1;j<256;j++)if(j>>(i&7)&1)mult[i/8][j]^=col;
        }
        auto next=[&](U x){
            U y=0;
            for(int j=0;j<8;j++,x>>=8)y^=mult[j][x&255];
            return y;
        };
        while(true){
            int head=int(values.size())-n;
            if(known.count(next(values[head])))break;
            for(int j=head;j<head+n;j++){
                U k=next(values[j]);need(known.insert(k).second);
                values.push_back(k);
            }
            need(int(values.size())<=count);
        }
        need(count%int(values.size())==0);
    }
    sort(values.begin(),values.end());
    return values;
}
static Poly expand(U x){
    Poly y{};
    for(;x;x&=x-1)for(int j:fibers[first(x)])flip(y,j);
    return y;
}
static void block(int a,int b){
    need(0<=a&&a<b&&b<=int(hiList.size()));
    auto t=clock();ans=Summary{};
    U h=0,sq=0;
    for(int i=a;i<b;i++)for(U f:loList){
        U d=hiList[i]^f^axes;
        int j=1;
        for(;j<36;j++)if(permute(d,j)<=d)break;
        if(j!=36)continue;
        U e=permute(d,inverseMap);
        if(!(ans.patterns%1024))need(product(d,e)==one);
        h+=d;sq+=d*d;
        ans.patterns++;
        full(expand(d),expand(e),d);
    }
    need(ans.patterns==ans.counts+ans.bad+ans.linear);
    cout<<"interval "<<powerGroup<<" "<<a<<" "<<b<<" "<<ans.patterns<<" "<<ans.patterns-ans.counts
        <<" "<<ans.linear<<" 0 0 0 0 0 "<<h<<" "<<sq<<" 0 0 "<<ans.linear<<" "<<ans.free_max
        <<" "<<ans.assignments<<" "<<ans.balanced<<" "<<ans.solutions<<endl;
    cerr<<"time "<<a<<" "<<b<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
}
static void run(int k){
    need(5<=k&&k<=7);
    setup(k);hiList=torus(upper,k==5?6:18,k==5?274625:262145);loList=torus(lower,6,65);
    cout<<"catalogue "<<k<<" "<<dim<<" "<<hiList.size()<<" "<<loList.size()<<" "<<hiList.size()<<endl;
    int a,b;
    while(cin>>a>>b)block(a,b);
    need(cin.eof());
}
}
int main(int argc,char**argv){
    if(argc==2&&atoi(argv[1])>=5){
        directSolve=true;
        graphExchange::run(atoi(argv[1]));
        return 0;
    }
    if(argc==2&&atoi(argv[1])==4){
        directSolve=true;
        catalogue37();int a,b;
        while(cin>>a>>b)run37(a,b);
        need(cin.eof());
        return 0;
    }
    need(argc==2&&atoi(argv[1])>=0&&atoi(argv[1])<4);
    make(atoi(argv[1]));init();prepare();if(g!=3)splitting();
    int a,b;
    while(cin>>a>>b)batch(a,b);
    need(cin.eof());
}
