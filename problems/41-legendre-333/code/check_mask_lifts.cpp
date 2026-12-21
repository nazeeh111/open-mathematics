// Independent recovery of signs. Project to smaller binary algebras,
// take inverses by powers, then split the sign equations by characters.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using Sign=bitset<333>;
using Pair=array<U,2>;
constexpr int N=333,J=34,W=60;
static int kind,dim,b,number;
static void need(bool q){if(!q){cerr<<"failed orbit check\n";exit(2);}}
static int i0(U x){return __builtin_ctzll(x);}
static int i1(U x){return 63-__builtin_clzll(x);}
static int weight(U x){return __builtin_popcountll(x);}
static U bit(int j){return U(1)<<j;}
static vector<int> small,big;
static int maj[N],part[N],orient[N],elt[N];
static Sign block[J];
static vector<int> verts[J],cell[W],inside[J];
static int hloc[W],pos[W];
static U jump[18][5][256],frobenius[5][256],multiply[J][5][256];
static void setup(int k){
    kind=k;number=k==3?9:3;
    int u=k==3?10:10+111*k;
    for(int v=1,j=0;j<number;j++){
        small.push_back(v);
        v=j==2||j==5?v*u%N*112%N:v*u%N;
    }
    sort(small.begin(),small.end());
    for(int h:small){
        for(int j:{h,N-h}){
            big.push_back(j);
            if(k!=3)big.push_back(j*73%N);
        }
    }
    sort(big.begin(),big.end());
    need(adjacent_find(big.begin(),big.end())==big.end());
    fill(maj,maj+N,-1);fill(part,part+N,-1);
    for(int i=1;i<N;i++)if(maj[i]<0){
        need(dim<J);
        for(int h:big){
            int j=i*h%N;
            if(maj[j]<0){maj[j]=dim;block[dim].set(j);verts[dim].push_back(j);}
        }
        dim++;
    }
    for(int i=1;i<N;i++)if(part[i]<0){
        need(b<W);
        pos[b]=i;hloc[b]=maj[i];inside[maj[i]].push_back(b);
        for(int u=number-1;u>=0;--u)for(int s:{1,-1}){
            int j=(N+i*s*small[u]%N)%N;
            if(part[j]<0){
                part[j]=b;elt[j]=u;orient[j]=s;
                cell[b].push_back(j);
            }
        }
        b++;
    }
    need(dim==(k==0?34:32)&&b==(k==3?32:k==0?58:56));
    set<array<int,J>> perms;
    for(int h=1;h<N;h++)if(gcd(h,N)==1){
        array<int,J> p{};
        for(int i=0;i<dim;i++)p[i]=maj[h*verts[i][0]%N];
        perms.insert(p);
    }
    need(int(perms.size())==(k==3?12:18));
    U prod[J][J]{};
    for(int i=0;i<dim;i++)for(int j=0;j<dim;j++){
        Sign r;
        for(int x:verts[j])r^=(block[i]<<x)|(block[i]>>(N-x));
        need(!r[0]);
        for(int c=0;c<dim;c++){
            int v=r[verts[c][0]];
            for(int t:verts[c])need(r[t]==v);
            prod[i][j]|=U(v)<<c;
        }
    }
    for(int i=0;i<dim;i++){
        int j=i/8;
        for(int h=1;h<256;h++)if(h>>(i%8)&1){
            int t=0;
            for(auto& q:perms)jump[t++][j][h]|=bit(q[i]);
            frobenius[j][h]|=bit(maj[2*verts[i][0]%N]);
            for(int s=0;s<dim;s++)multiply[s][j][h]^=prod[s][i];
        }
    }
}
static U map_bits(const U tab[][256],U x){
    U y=0;
    for(int j=0;j<5;j++,x>>=8)y^=tab[j][x&255];
    return y;
}
static U mul(U x,U y){
    U u=0;
    for(;x;x&=x-1)u^=map_bits(multiply[i0(x)],y);
    return u;
}
static U highpart(Sign x){
    Sign a=x;
    // In characteristic two the coefficient at a site is the
    // parity on its class, summed over the indicated moduli.
    for(int d:{111,9,3,37}){
        if(d==37&&kind!=3)continue;
        for(int i=0;i<d;i++){
            bool t=false;
            for(int j=i;j<N;j+=d)t^=x[j];
            if(t)for(int j=i;j<N;j+=d)a.flip(j);
        }
    }
    need(!a[0]);
    U u=0;
    for(int i=0;i<dim;i++){
        int q=a[verts[i][0]];
        u|=U(q)<<i;
        for(int j:verts[i])need(a[j]==q);
    }
    return u;
}
static vector<Pair> factors(bool high){
    U eq[J]{},unit=0;
    vector<U> values{0};
    for(int j=0;j<dim;j++){
        U u=highpart(block[j])^(high?0:bit(j));
        unit^=u;
        while(u){
            int i=i1(u);
            if(eq[i])u^=eq[i];
            else{
                eq[i]=u;
                int n=values.size();
                for(int t=0;t<n;t++)values.push_back(values[t]^u);
                break;
            }
        }
    }
    need(int(values.size())==(1<<(high?18:dim-18)));
    int f=kind==3?12:18;
    vector<Pair> out;
    sort(values.begin(),values.end());
    for(U u:values)if(u){
        U t=u;
        for(int i=0;i<f-2;i++)t=mul(map_bits(frobenius,t),u);
        t=map_bits(frobenius,t);
        if(mul(t,u)==unit)out.push_back({u,t});
    }
    return out;
}
struct Catalog{
    vector<Pair> lower,upper;
    vector<vector<int>> ties;
    void init(){
        lower=factors(false);
        auto all=factors(true);
        for(auto u:all){
            vector<int> w;
            bool ok=true;
            for(int j=0;j<2*216/int(big.size());j++){
                U z=map_bits(jump[j/2],u[j&1]);
                if(z<u[0]){ok=false;break;}
                if(z==u[0])w.push_back(j);
            }
            if(ok){
                need(!w.empty()&&w[0]==0);
                w.erase(w.begin());ties.push_back(w);upper.push_back(u);
            }
        }
        cout<<"catalogue "<<kind<<" "<<dim<<" "<<all.size()<<" "<<lower.size()<<" "<<upper.size()<<endl;
    }
};
// For each ordered pair of large orbits count the edges from
// the first to the second. Use one lag representative per small orbit.
struct Bin{
    U lo=0,hi=0;
    void add(Bin q){hi^=q.hi^(lo&q.lo);lo^=q.lo;}
};
struct Entry{
    U a=0,b=0;
    Bin w[2]{};
    void extend(const Entry& t){
        a^=t.a;b^=t.b;
        for(int k=0;k<2;k++)w[k].add(t.w[k]);
    }
};
struct Part{
    Entry w[5][256];
    U self=0;
};
static Part data0[J];
static int halves[5][256];
static U blockmask[5][256];
static void initialize(){
    for(int i=0;i<dim;i++){
        auto& index=data0[i];
        Entry h[J]{};
        for(int t:inside[i])index.self|=bit(t);
        for(int l=0;l<b;l++){
            int s=pos[l],r[J]{},y[J]{},counts[2][J]{};
            for(int x:verts[i]){
                int z=(x+s)%N;
                if(!z||z==N-x)continue;
                int j=maj[z];
                int side=part[x]!=inside[i][0];
                counts[side][j]^=1;
                if(j>=i){r[j]++;y[j]+=orient[x]*orient[z];}
            }
            // A single edge from -s/2 to s/2. It is present in both signs.
            if(maj[(s%2?(N-s)/2:s/2)]==i){r[i]++;y[i]--;}
            for(int j=0;j<dim;j++){
                auto& e=h[j];
                if(counts[0][j])e.a|=bit(l);
                if(counts[1][j])e.b|=bit(l);
                if(j<i)continue;
                if(j==i){
                    // The unique odd diagonal accounts for the added 1 in (F_s+1)/2.
                    int t=r[j]&1;r[j]=(r[j]+t)/2;y[j]=(y[j]+t)/2;
                }
                for(int d:{0,1}){
                    unsigned val=d?y[j]:r[j];
                    if(val&1)e.w[d].lo|=bit(l);
                    if(val&2)e.w[d].hi|=bit(l);
                }
            }
        }
        for(int j=0;j<5;j++)for(int m=1;m<256;m++){
            int t=j*8+i0(m);if(t>=dim)continue;
            int w=m&(m-1);
            index.w[j][m]=index.w[j][w];
            index.w[j][m].extend(h[t]);
        }
    }
    for(int j=0;j<5;j++)for(int m=1;m<256;m++){
        int t=j*8+i0(m);if(t>=dim)continue;
        int w=m&(m-1);
        halves[j][m]=halves[j][w]+int(verts[t].size()/2);
        blockmask[j][m]=blockmask[j][w]|data0[t].self;
    }
}
struct System{
    U x[64]{},id[64];
    int nullity=0;
    U free[W];
    void insert(U a,int i){
        U u=bit(i);
        while(a){
            int j=i1(a);
            if(!x[j]){x[j]=a;id[j]=u;return;}
            a^=x[j];u^=id[j];
        }
        free[nullity++]=u;
    }
    bool solve(U a,U& u)const{
        u=0;
        while(a){
            int j=i1(a);if(!x[j])return false;
            a^=x[j];u^=id[j];
        }
        return true;
    }
};
static int countHalf(U c){
    int s=0;
    for(int j=0;j<5;j++,c>>=8)s+=halves[j][c&255];
    return s;
}
static U total[17];
using Colors=array<U,4>;
template<int groups>static bool solve(U d,U e,Colors& c,int& center,System& lin,U& u){
    c={(bit(dim)-1)^(d|e),d&~e,e&~d,d&e};
    int n=countHalf(c[3]);if(n&1)return false;
    total[1]++;
    int r=countHalf(c[0]);center=r&1;
    U origin=map_bits(blockmask,c[0]);
    // Every edge to 0 joins the symmetric color 0.
    Bin rhs{origin,origin&U(-center)};
    for(int k=0;k<4;k++){
        U m=c[k];int chi=(k==1||k==2);
        int fix=k&&m?inside[i1(m)].back():-1;
        for(U w=m;w;w&=w-1){
            int i=i0(w);
            auto& tab=data0[i];
            U a=0,q=0;
            for(int j=0;j<groups;j++){
                auto& h=tab.w[j][m>>(8*j)&255];
                a^=h.a;q^=h.b;rhs.add(h.w[chi]);
            }
            U extra=k==0?bit(b):k==3?bit(b+1):0;
            int t=inside[i][0];
            if(!k)a^=bit(t);
            if(t!=fix)lin.insert(a^extra,t);
            if(inside[i].size()>1){
                t=inside[i][1];
                if(!k)q^=bit(t);
                if(t!=fix)lin.insert(q^extra,t);
            }
        }
    }
    need(!rhs.lo);
    U z=rhs.hi^(U(r/2%2)<<b)^(U(n/2%2)<<(b+1));
    if(!lin.solve(z,u))return false;
    total[2]++;return true;
}
// Two planes for elements a+b*w, where w^2=1+w.
struct Vec{
    U a=0,b=0;
    Vec operator+(Vec y)const{return {a^y.a,b^y.b};}
    Vec times(int j)const{
        if(j==2)return {b,a^b};
        if(j==3)return {a^b,a};
        return *this;
    }
    int get(int i)const{return (a>>i&1)+2*(b>>i&1);}
    U support()const{return a|b;}
};
struct Stratum{
    int labels[N]{};
    U active=0;
    Vec effect[W][5][256];
    void build(const array<int,N>& chi){
        for(int t=0;t<b;t++){
            bool yes=true;
            for(int h:small)if(part[pos[t]*h%N]==t&&
                (pos[t]*h%N==pos[t]||pos[t]*h%N==N-pos[t])&&chi[h])yes=false;
            if(!yes)continue;
            active|=bit(t);
            for(int s:cell[t]){
                int u=small[elt[s]];
                need((pos[t]*u)%N==(orient[s]>0?s:N-s));
                labels[s]=chi[u]+1;
                for(int v:small)if(s==pos[t]*v%N||N-s==pos[t]*v%N)need(chi[v]+1==labels[s]);
            }
            Vec raw[J]{};
            for(int j=0;j<b;j++)for(int x:cell[t]){
                int z=(x+pos[j])%N;
                if(!z||z==N-x)continue;
                auto& r=raw[maj[z]];
                if(labels[x]&1)r.a^=bit(j);
                if(labels[x]&2)r.b^=bit(j);
            }
            for(int i=0;i<5;i++)for(int m=1;m<256;m++){
                int v=i*8+i0(m);
                if(v<dim)effect[t][i][m]=effect[t][i][m&(m-1)]+raw[v];
            }
        }
    }
    void append(const Colors& C,vector<Sign>& freedom)const{
        Vec piv[W]{},coef[W];
        for(int k=0;k<4;k++){
            U h=C[k],sites=map_bits(blockmask,h)&active;
            for(;sites;sites&=sites-1){
                int t=i0(sites);Vec x{};
                for(int i=0;i<5;i++)x=x+effect[t][i][h>>(8*i)&255];
                if(!k)x.a^=bit(t);
                need(!(x.support()&~active));
                Vec arg{bit(t),0};
                bool dep=true;
                while(x.support()){
                    int q=i1(x.support()),y=x.get(q);
                    if(!piv[q].support()){
                        int inv=y==1?1:5-y;
                        piv[q]=x.times(inv);coef[q]=arg.times(inv);
                        dep=false;break;
                    }
                    x=x+piv[q].times(y);
                    arg=arg+coef[q].times(y);
                }
                if(!dep)continue;
                Sign a,c;
                for(int j=1;j<N;j++)if(labels[j]){
                    Vec v=arg.times(labels[j]);
                    a[j]=(v.b>>part[j])&1;
                    c[j]=((v.a^v.b)>>part[j])&1;
                }
                freedom.push_back(a);freedom.push_back(c);
            }
        }
    }
};
static Stratum strata[4];
static int ns;
static void prepare(){
    int orbit=0;
    for(int r:{0,1,2})for(int s:{0,1,2}){
        if(r==0&&s!=1)continue;
        if(r==2||(r&&kind!=3))continue;
        array<int,N> chi{};
        for(int j=0,u=1;j<3;j++,u=u*(kind==3?10:10+111*kind)%N)
            for(int i=0,v=u;i<(kind==3?3:1);i++,v=v*112%N)
                chi[v]=(i*r+j*s)%3;
        for(int u:small)for(int v:small)need((chi[u]+chi[v])%3==chi[u*v%N]);
        strata[ns].build(chi);orbit+=2*weight(strata[ns].active);
        ns++;
    }
    need(ns==(kind==3?4:1)&&b+orbit==166);
}
static void actual(const Sign& p,const Sign& q){
    total[14]++;
    if(p.count()!=166||q.count()!=166)return;
    total[15]++;
    for(int i=166;i>0;i--){
        int k=int((p&((p<<i)|(p>>(333-i)))).count()+(q&((q<<i)|(q>>(333-i)))).count());
        need(k%4==1);
        if(k!=165)return;
    }
    total[16]++;
    cout<<"solution\n";
    for(auto t:{p,q}){
        for(int j=0;j<N;j++)cout<<(t[j]?'-':'+');
        cout<<endl;
    }
    exit(9);
}
static void visit(U d,U e){
    total[0]++;
    U fingerprint=d*6364136223846793005ULL+e;
    total[8]+=fingerprint;total[9]+=fingerprint*fingerprint;
    Colors C;int center;System lin;U z;
    if(!(kind==0?solve<5>(d,e,C,center,lin,z):solve<4>(d,e,C,center,lin,z)))return;
    total[12]++;
    vector<Sign> freedom;
    for(int i=0;i<ns;i++)strata[i].append(C,freedom);
    Sign p,D;
    p[0]=center;
    for(int j=1;j<N;j++){
        D[j]=d>>maj[j]&1;
        p[j]=((z>>part[j])&1)^((orient[j]<0)&&((d^e)>>maj[j]&1));
    }
    for(int t=0;t<lin.nullity;t++){
        Sign w;
        for(int j=1;j<N;j++)w[j]=(lin.free[t]>>part[j])&1;
        freedom.push_back(w);
    }
    need(freedom.size()<28);
    total[13]=max(total[13],U(freedom.size()));
    for(int i=0;i<(1<<int(freedom.size()));i++){
        if(i)p^=freedom[i0(i)];
        actual(p,p^D);
    }
}
int main(int argc,char**argv){
    need(argc==2&&atoi(argv[1])>=0&&atoi(argv[1])<4);
    setup(atoi(argv[1]));initialize();prepare();
    Catalog cat;cat.init();
    int lo,hi;
    while(cin>>lo>>hi){
        fill(total,total+17,0);auto t=clock();
        need(0<=lo&&lo<hi&&hi<=int(cat.upper.size()));
        for(int i=lo;i<hi;i++)for(auto v:cat.lower){
            bool ok=true;
            for(int s:cat.ties[i])if(map_bits(jump[s/2],v[s&1])<v[0]){ok=false;break;}
            if(ok)visit(v[0]^cat.upper[i][0],v[1]^cat.upper[i][1]);
        }
        cout<<"interval "<<kind<<" "<<lo<<" "<<hi;
        for(U v:total)cout<<" "<<v;
        cout<<endl;
        cerr<<"time "<<lo<<" "<<hi<<" "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
