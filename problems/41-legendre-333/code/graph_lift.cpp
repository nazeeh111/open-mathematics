// Enumerate sign lifts of a specified pair at 9 and 111 with graph action.
// The required partner is recovered modulo three and checked over the integers.
#include <ctime>
#include <memory>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Mask=array<U,6>;
using Triple=array<int,3>;
constexpr int step=2000000;
constexpr int coarse=28000000;
constexpr int fine=25846362;
static int cs[333];
static void require(bool v){if(!v){cerr<<"sign lift failure\n";exit(2);}}
static int first=0,last=1000000000;
static bool direct=false;

static int graph=0;            // (r,j) -> ((1+3*graph)r,10j)

static int crt(int r,int j){return (37*r+297*j)%333;}
static I mag(int a,int b){return 4*(I(a)*a+I(a)*b+I(b)*b);}
static int nearest(int x){return (x+(x<0?-step/2:step/2))/step;}
static int sign(const Mask& a,int i){return 1-2*int((a[i/64]>>(i%64))&1);}
struct Block {
    Mask neg;
    // Real parts after multiplication by 1, omega, omega^2.
    Triple f[12];
};
struct Option {Triple val;Mask neg;};
struct Pieces {
    vector<Block> sets[3];
    int nine[9],small[111],t;
    vector<Option> letters[13];
    void emit(const Mask& neg){
        Block a{};
        a.neg=neg;
        for(int i=t;i<333;i+=3){
            int x=sign(neg,i);
            for(int k=0,d=1;k<12;k++,d=d*2%37)
                for(int r=0;r<3;r++)a.f[k][r]+=x*cs[((37+9*d)*i+111*r)%333];
        }
        sets[t].push_back(a);
    }
    void list(int h,Triple sums,Mask x){
        if(h==13){
            require(sums==Triple{});
            emit(x);return;
        }
        for(auto& v:letters[h]){
            Triple u=sums;
            for(int k=0;k<3;k++)u[k]-=v.val[k];
            if(max({abs(u[0]),abs(u[1]),abs(u[2])})>12-h)continue;
            Mask y=x;
            for(int i=0;i<6;i++)y[i]|=v.neg[i];
            list(h+1,u,y);
        }
    }
    void moving(){
        // For t=1,2 every orbit off the center is a 3-cycle
        // on the row indices, so the row sums follow from the margin.
        // At t=1 normalize the first mixed orbit by decimating r.
        bool fixed=false;
        for(int h=0;h<13;h++){
            letters[h].clear();
            int j=h?((1<<(h-1))%37):0;
            int z=small[crt(t,j)%111];
            if(!h)require(abs(z)==3);
            for(int a:{-1,1})for(int b:{-1,1})for(int c:{-1,1}){
                if(a+b+c!=z)continue;
                if(t==1 && !fixed && abs(z)==1 && a!=-z)continue;
                Mask neg{};
                Triple u{a,b,c};
                for(int k=0;k<3;k++)for(int v=0,w=j;v<3;v++,w=w*10%37){
                    int r=t+3*((k+v*graph*t)%3),i=crt(r,w);
                    require(small[i%111]==z);
                    if(u[k]<0)neg[i/64]|=U(1)<<(i%64);
                }
                letters[h].push_back({Triple{},neg});
            }
            if(abs(z)==1)fixed=true;
        }
        if(t==1)require(fixed);
        list(0,Triple{},Mask{});
    }
    void init(){

        for(t=0;t<3;t++){
            if(graph&&t){moving();continue;}
            Triple a{};
            for(int k=0;k<3;k++){
                int v=nine[t+3*k],c=(v-1)%6?-1:1;
                require((v-c)%6==0);
                a[k]=(v-c)/3;
            }
            for(int h=0;h<13;h++){
                letters[h].clear();
                int j=h?((1<<(h-1))%37):0;
                int value=small[crt(t,j)%111];
                for(int u:{-1,1})for(int v:{-1,1})for(int w:{-1,1}){
                    if(u+v+w!=value)continue;
                    Triple signs={u,v,w};
                    Mask neg{};
                    bool ok=true;
                    for(int k=0;k<3;k++){
                        int r=t+3*k;
                        if(!h && (nine[r]-signs[k])%6)ok=false;
                        for(int l:{1,10,26}){
                            int i=crt(r,(j*l)%37);
                            require(small[i%111]==value);
                            if(signs[k]<0)neg[i/64]|=U(1)<<(i%64);
                        }
                    }
                    if(ok)letters[h].push_back({h?signs:Triple{},neg});
                }
            }
            list(0,a,Mask{});
            require(!sets[t].empty());
        }
    }
};
static Pieces rows[2];
static Mask merge(int which,const Triple& ids){
    Mask z{};
    for(int t=0;t<3;t++){
        const Mask& a=rows[which].sets[t][ids[t]].neg;
        for(int i=0;i<6;i++)z[i]|=a[i];
    }
    return z;
}
static void audit(int which,const Mask& a){
    int n[9]={},m[111]={};
    for(int i=0;i<333;i++){
        int v=sign(a,i);
        require(v==sign(a,crt(i*(1+3*graph),i*10)));
        n[i%9]+=v;m[i%111]+=v;
    }
    for(int i=0;i<9;i++)require(n[i]==rows[which].nine[i]);
    for(int i=0;i<111;i++)require(m[i]==rows[which].small[i]);
}

using Dbl=array<U,12>;
using A=array<int,111>;
using X=array<int,9>;
using T=array<int,3>;
static void need(bool x){if(!x){cerr<<"inconsistent lift input\n";exit(2);}}
static int mod(int i){return (i%3+3)%3;}

static int sig(int x){return (x+600)%6==1?1:-1;}
static void set1(Mask& a,int i){a[i/64]|=U(1)<<(i%64);}
static int get1(const Mask& a,int i){return int(a[i/64]>>(i%64)&1);}
static void joinMask(Mask& a,const Mask& b){for(int i=0;i<6;i++)a[i]|=b[i];}
static Dbl doubled(const Mask& a){
    Dbl out{};
    for(int i=0;i<6;i++){ out[i]|=a[i];out[i+5]|=a[i]<<13;out[i+6]|=a[i]>>51; }
    return out;
}
static inline int countat(const Dbl& x,int d){
    int h=d/64,b=d%64,r=0;
    for(int j=0;j<6;j++){
        U m=x[j];if(j==5)m&=8191;
        U n=x[h+j]>>b;
        if(b)n|=x[h+j+1]<<(64-b);
        r+=__builtin_popcountll(m&n);
    }
    return r;
}
static int rep[13],cls[37],lag[18];
static void init(){
    cls[0]=12;rep[12]=0;
    for(int i=0,j=1;i<36;i++,j=j*2%37){cls[j]=i%12;if(i<12)rep[i]=j;}
    for(int i=0;i<18;i++)lag[i]=crt(i>=6,rep[i<6?i:i-6]);
}
static void verify(const Mask& a,const A& r,const X& x){
    A b{};X c{};
    for(int j=0;j<333;j++){
        int s=get1(a,j);need(s==get1(a,(10+111*graph)*j%333));
        b[j%111]+=1-2*s;c[j%9]+=1-2*s;
    }
    need(b==r&&c==x);
}
// Two bit planes for vectors over F_3 of length at most 32.
static inline U neg(U a){return (a<<32)|(a>>32);}
static inline U add(U a,U b){U t=a^b;return (t&~neg(t))|neg(a&b);}
static inline U sx(int i,int x){return x?U(1)<<(i+32*(x-1)):0;}
static inline int get(U a,int i){return (a>>i&1)+2*(a>>(i+32)&1);}
static inline U term(U a,int x){return x==1?a:x?neg(a):0;}
static inline U sub(U a,U b){return add(a,neg(b));}
static inline int dot(U a,U b){return mod(__builtin_popcountll(a&b)-__builtin_popcountll(a&neg(b)));}
struct FQ{U f=0,q=0;};
static FQ power(const Mask& y,bool complement){
    auto d=doubled(y);FQ w;
    for(int k=0;k<18;k++){
        int h=countat(d,lag[k]),v=countat(d,(lag[k]+111)%333);
        w.f|=sx(k,mod(complement?h-v:v-h));
        w.q|=sx(k,mod(complement?-h:h));
    }
    return w;
}
static FQ blocks(int b[9]){
    FQ y;
    for(int t=0;t<1;t++){
        y.f|=sx(18+t,mod(b[t+3]-b[t+6]));
        y.q|=sx(18+t,mod(b[t+3]+b[t+6]));
    }
    return y;
}
static FQ targets(const X& x){
    int b[9];
    for(int j=0;j<9;j+=3){
        int r=37-x[j]-2*(sig(x[j])<0);need(r%6==0);
        b[j]=r/6;
    }
    return blocks(b);
}
struct Domain{
    A r{};X x{};
    Mask basic{};
    U trace=0;
    int n=0;
    Mask choices[32][3]{};
    void init(const A& b,const X& y){
        r=b;x=y;
        for(int t=0;t<3;t++)for(int m=0;m<=12;m++){
            int h=rep[m],s=r[crt(t,h)%111];
            if(m==12){
                if(t==0){for(int k=0;k<3;k++)if(sig(x[3*k])<0)set1(basic,crt(3*k,0));}
                else{
                    need(abs(s)==3);
                    if(s<0)for(int k=0;k<3;k++)set1(basic,crt(t+3*k,0));
                }
            }else if(abs(s)==3){
                if(s<0)for(int j:{1,10,26})for(int k=0;k<3;k++)set1(basic,crt(t+3*k,j*h%37));
            }else{
                need(n<32&&abs(s)==1);
                for(int a=0;a<3;a++)for(int k=0;k<3;k++)if((s==1)==(k==a))
                    for(int v=0,j=h;v<3;v++,j=j*10%37)set1(choices[n][a],crt(t+3*(k+v*t*graph),j));
                n++;
            }
        }
    }
    Mask sign(U u)const{
        auto m=basic;
        for(int i=0;i<n;i++)joinMask(m,choices[i][get(u,i)]);
        return m;
    }
    FQ value(U u)const{
        Mask m=sign(u);auto y=power(m,false);int b[9]{};
        for(int r=0;r<9;r+=3)for(int i=0;i<12;i++)b[r]+=get1(m,crt(r,rep[i]));
        auto z=blocks(b);
        return {y.f|z.f,y.q|z.q};
    }
};
struct Affine{
    int rank=0,n=0;
    FQ origin;
    U row[19]{},op[19]{},base[32]{};
    int pivots[19]{};
    void init(const Domain& d){
        n=d.n;origin=d.value(0);
        for(int j=0;j<n;j++){
            U a=sub(d.value(U(1)<<j).f,origin.f);
            for(int i=0;i<19;i++)row[i]|=sx(j,get(a,i));
        }
        for(int i=0;i<19;i++)op[i]=U(1)<<i;
        U skip=0;
        for(int j=0;j<n;j++){
            int k=rank;
            while(k<19&&!get(row[k],j))++k;
            if(k==19)continue;
            int h=rank++;
            swap(row[k],row[h]);swap(op[k],op[h]);
            if(get(row[h],j)==2){row[h]=neg(row[h]);op[h]=neg(op[h]);}
            for(int i=0;i<19;i++)if(i!=h){
                int t=get(row[i],j);
                row[i]=sub(row[i],term(row[h],t));
                op[i]=sub(op[i],term(op[h],t));
            }
            pivots[h]=j;base[h]=U(1)<<j;skip|=base[h];
        }
        int k=rank;
        for(int j=0;j<n;j++)if(!(skip>>j&1)){
            U u=U(1)<<j;
            for(int i=0;i<rank;i++)u|=sx(pivots[i],get(neg(row[i]),j));
            base[k++]=u;
        }
        need(k==n);
    }
    bool solve(U b,U& v)const{
        b=sub(b,origin.f);v=0;
        for(int i=0;i<rank;i++)v|=sx(i,dot(op[i],b));
        for(int i=rank;i<19;i++)if(dot(op[i],b))return false;
        return true;
    }
    U restore(U w)const{
        U x=0;
        for(int i=0;i<n;i++)x=add(x,term(base[i],get(w,i)));
        return x;
    }
};

constexpr int W=5,S=243;
struct Poly{
    int n; U constant,lin[32]{},q[32][32]{};
    void init(const Domain& d,const Affine& m){
        n=m.n;constant=m.origin.q;
        for(int i=0;i<n;i++){
            auto a=d.value(m.base[i]),b=d.value(neg(m.base[i]));
            U p=sub(a.q,constant),r=sub(b.q,constant);
            lin[i]=sub(r,p);q[i][i]=neg(add(p,r));
            need(add(a.f,b.f)==neg(m.origin.f));
            if(i>=m.rank)need(a.f==m.origin.f);
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            U v=add(m.base[i],m.base[j]);
            auto h=d.value(v);
            U g=sub(sub(h.q,constant),add(lin[i],lin[j]));
            q[j][i]=q[i][j]=sub(g,add(q[i][i],q[j][j]));
        }
    }
    U eval(U w,int lo,int hi,bool full) const{
        U z=full?constant:0;
        for(int i=lo;i<hi;i++){
            int x=get(w,i);if(!x)continue;
            U t=full?lin[i]:0;
            for(int k=lo;k<i;k++)t=add(t,term(q[i][k],get(w,k)));
            z=add(z,add(q[i][i],term(t,x)));
        }
        return z;
    }
};
using Bitset=array<U,4>;
struct Pref{U digits,offset,l[W];};
static U digits(int x,int j){
    U u=0;
    while(x){u|=sx(j++,x%3);x/=3;}
    return u;
}
static int ipow(int i){int n=1;while(i--)n*=3;return n;}
static inline int index3(U h,const U* l,int j){
    int b=0;
    for(int k=W-1;k>=0;k--)b=b*3+get(l[k],j);
    return b*3+get(h,j);
}
struct Solver {
    Domain d;
    Affine m;
    Poly p;
    int cut;
    vector<Pref> front;
    Bitset table[19][3*S]{};
    U tail[S]{};
    U stats[6]{};
    U testpoint=0;
    bool planted=false,found=false;
    void init(const A& b,const X& y){
        d.init(b,y);m.init(d);p.init(d,m);
        cut=m.n-W;need(cut>=m.rank&&cut-m.rank<=10);
        for(int i=0;i<ipow(cut-m.rank);i++){
            U v=digits(i,m.rank);
            Pref r{v,p.eval(v,m.rank,cut,false),{}};
            for(int k=0;k<W;k++)for(int j=m.rank;j<cut;j++)
                r.l[k]=add(r.l[k],term(p.q[cut+k][j],get(v,j)));
            front.push_back(r);
        }
        for(int i=0;i<S;i++){
            U v=digits(i,0);tail[i]=digits(i,cut);
            U off=p.eval(tail[i],cut,m.n,false);
            for(int b=0;b<S;b++){
                int w=dot(digits(b,0),v);
                for(int j=0;j<19;j++){
                    int r=mod(-w-get(off,j));
                    table[j][3*b+r][i/64]|=U(1)<<(i%64);
                }
            }
        }
    }
    U ns=0,sxsum=0,square=0,fail[167]{};
    void point(const Mask& a,const X& y,FQ target,U idx){
        U u=m.restore(idx);auto e=d.value(u);
        need(e.f==target.f&&e.q==target.q);
        if(planted){found|=u==testpoint;return;}
        stats[3]++;
        auto b=d.sign(u);
        X z{};for(int i=0;i<333;i++)z[i%9]+=1-2*get1(b,i);
        if(z!=y)return;
        stats[4]++;verify(b,d.r,y);
        auto p=doubled(a),q=doubled(b);
        for(int s=1;s<=166;s++)if(countat(p,s)+countat(q,s)!=165){
            fail[s]++;
            U code=0;for(U k:a)code=code*100003+k;for(U k:b)code=code*100003+k;
            sxsum+=code;square+=code*code;
            cout<<"reject "<<ns<<" "<<s;
            for(auto t:{a,b})for(U k:t)cout<<" "<<k;
            cout<<"\n";
            return;
        }
        for(int s=1;s<333;s++)need(countat(p,s)+countat(q,s)==165);
        stats[5]++;
        cout<<"solution\n";
        for(auto t:{a,b}){for(int i=0;i<333;i++)cout<<(get1(t,i)?'-':'+');cout<<endl;}
        exit(0);
    }
    void solve(const Mask& a,const X& y,FQ target,bool brute=false){
        stats[0]++;
        U v;if(!m.solve(target.f,v))return;
        stats[1]++;
        U b=sub(p.eval(v,0,m.rank,true),target.q);
        U l[32]{};
        for(int j=m.rank;j<m.n;j++){
            l[j]=p.lin[j];
            for(int i=0;i<m.rank;i++)l[j]=add(l[j],term(p.q[i][j],get(v,i)));
        }
        if(brute){
            for(int i=0;i<ipow(m.n-m.rank);i++){
                U w=v|digits(i,m.rank);
                if(p.eval(w,0,m.n,true)==target.q)point(a,y,target,w);
            }
            return;
        }
        for(auto& z:front){
            U r=add(b,z.offset);
            for(int j=m.rank;j<cut;j++)r=add(r,term(l[j],get(z.digits,j)));
            U g[W];
            for(int j=0;j<W;j++)g[j]=add(l[cut+j],z.l[j]);
            Bitset keep=table[0][index3(r,g,0)];
            for(int j=1;j<19;j++){
                auto& set=table[j][index3(r,g,j)];
                for(int i=0;i<4;i++)keep[i]&=set[i];
                if(!(keep[0]|keep[1]|keep[2]|keep[3]))break;
            }
            for(int j=0;j<4;j++)for(U set=keep[j];set;set&=set-1){
                int i=64*j+__builtin_ctzll(set);
                need(i<S);point(a,y,target,v|z.digits|tail[i]);
            }
        }
    }
    void controls(){
        planted=true;
        U seed=17;
        for(int j=0;j<12;j++){
            testpoint=0;
            for(int k=0;k<m.n;k++){seed=seed*6364136223846793005ULL+1;testpoint|=sx(k,(seed>>44)%3);}
            auto e=d.value(testpoint);found=false;
            solve(Mask{},d.x,e);need(found);
        }
        planted=false;
        fill(stats,stats+6,0);
    }
};
struct Grid {
    // For a rounded sum of the first two blocks return a bit set of
    // possible third blocks. Each input contributes a vertical interval.
    int r,w,n;
    vector<U> mask;
    const U* get(int p,int q)const{
        if(abs(p)>r || abs(q)>r)return nullptr;
        return &mask[((p+r)*w+q+r)*n];
    }
    void init(const vector<Block>& tail,int f){
        int hi=0;
        for(auto& a:tail)hi=max({hi,abs(a.f[f][0]),abs(a.f[f][1])});
        r=(hi+coarse+step-1)/step;
        w=2*r+1;n=(int(tail.size())+63)/64;
        mask.assign(size_t(w)*w*n,0);
        vector<U> toggle((w+1)*n);
        constexpr I lim=3*I(coarse)*coarse;
        for(int p=-r;p<=r;p++){
            fill(toggle.begin(),toggle.end(),0);
            for(int h=0;h<int(tail.size());h++){
                int a=step*p+tail[h].f[f][0],b=tail[h].f[f][1];
                if(abs(a)>coarse)continue;
                int num=-a-2*b;
                int lo=(num-(num<0?2*step-1:0))/(2*step),up=lo+1;
                while(lo>=-r && mag(a,b+step*lo)<=lim)--lo;
                while(up<=r && mag(a,b+step*up)<=lim)++up;
                if(lo+1>=up)continue;
                require(lo+1>=-r && up<=r+1);
                toggle[(lo+1+r)*n+h/64]^=U(1)<<(h%64);
                toggle[(up+r)*n+h/64]^=U(1)<<(h%64);
            }
            for(int q=0;q<w;q++)for(int h=0;h<n;h++){
                int j=q*n+h;
                if(q)toggle[j]^=toggle[j-n];
                mask[(p+r)*w*n+j]=toggle[j];
            }
        }
    }
};
struct Screen {
    Grid g[12];
    int side,perm[3];
    U visits=0,survivors=0;
    Solver* solver;
    X target;
    FQ rhs;
    A input; X actual;
    U fingerprint=0,squares=0;
    void keep(int i,int j,int k){
        ++survivors;
        Triple x{};
        x[perm[0]]=i;x[perm[1]]=j;x[perm[2]]=k;
        auto bits=merge(side,x);
        U z=0;for(auto u:bits)z=z*100003+u;
        fingerprint+=z;squares+=z*z;
        solver->ns=survivors;
        auto p=power(bits,true);
        FQ b{p.f|rhs.f,p.q|rhs.q};
        if((survivors&(survivors-1))==0){verify(bits,input,actual);audit(side,bits);}
        solver->solve(bits,target,b);
    }
    void run(int s){
        side=s;
        auto& z=rows[side].sets;
        for(int t=0;t<3;t++)perm[t]=t;
        sort(perm,perm+3,[&](int a,int b){return make_pair(z[a].size(),a)<make_pair(z[b].size(),b);});
        auto& a=z[perm[0]];auto& b=z[perm[1]];auto& c=z[perm[2]];
        int na=int(a.size()),nb=int(b.size()),nc=int(c.size());
        cout<<"blocks "<<s;for(auto& q:z)cout<<" "<<q.size();cout<<endl;
        if(!direct)for(int f=0;f<12;f++)g[f].init(c,f);
        int d=(perm[0]+3-perm[2])%3;
        require(d==1 || d==2);
        for(int i=first;i<min(na,last);++i)for(int j=0;j<nb;++j){
            visits+=nc;
            const U* cut[36];
            int u[36],v[36],cost[36],order[36];
            bool empty=false;
            int high=0;
            for(int t=0;t<36;t++){
                int f=t/3,m=d*t%3,n=(3-m)%3;
                u[t]=a[i].f[f][m]+b[j].f[f][n];
                v[t]=a[i].f[f][(m+1)%3]+b[j].f[f][(n+1)%3];
                if(!direct){
                    int x=nearest(u[t]),y=nearest(v[t]);
                    cut[t]=g[f].get(x,y);
                    if(!cut[t]){empty=true;break;}
                    cost[t]=x*x+x*y+y*y;
                    if(cost[t]>cost[high])high=t;
                    order[t]=t;
                }
            }
            if(empty)continue;
            if(!direct){
                swap(order[0],order[high]);
                for(int t=1;t<4;t++){
                    int best=t;
                    for(int k=t+1;k<36;k++)if(cost[order[k]]>cost[order[best]])best=k;
                    swap(order[t],order[best]);
                }
            }
            for(int q=0;q<(nc+63)/64;q++){
                U mask=~U(0);
                if(!direct){
                    mask=cut[order[0]][q]&cut[order[1]][q]&cut[order[2]][q]&cut[order[3]][q];
                    for(int t=4;t<36&&mask;++t)mask&=cut[order[t]][q];
                }else if(nc-64*q<64)mask=(U(1)<<(nc-64*q))-1;
                while(mask){
                    int k=64*q+__builtin_ctzll(mask);mask&=mask-1;
                    require(k<nc);
                    bool ok=true;
                    for(int t=0;t<36;t++){
                        int f=t/3;
                        int x=u[t]+c[k].f[f][0],y=v[t]+c[k].f[f][1];
                        if(mag(x,y)>3*I(fine)*fine){ok=false;break;}
                    }
                    if(ok)keep(i,j,k);
                }
            }
        }
        cout<<"visit "<<side<<" "<<visits<<" retained "<<survivors<<endl;
    }
};
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    int mode=argc==2?atoi(argv[1]):0;
    int cut;need(bool(cin>>cut)&&cut==25846028);
    for(int& x:cs)need(bool(cin>>x));
    int task;
    while(cin>>task){
        auto start=clock();
        int interval;need(bool(cin>>graph>>first>>last>>interval));
        need(graph==1||graph==2);
        X x{},y{};A a{},b{};
        for(int& k:x)need(bool(cin>>k));
        for(int& k:a)need(bool(cin>>k));
        for(int& k:y)need(bool(cin>>k));
        for(int& k:b)need(bool(cin>>k));
        auto solver=make_unique<Solver>();
        auto& s=*solver;
        s.d.init(b,y);s.m.init(s.d);
        cout<<"rank "<<task<<" "<<s.m.n<<" "<<s.m.rank<<endl;
        if(mode==1)continue;
        solver=make_unique<Solver>();auto& so=*solver;
        so.init(b,y);so.controls();
        rows[0]=Pieces{};
        auto& r=rows[0];
        copy(x.begin(),x.end(),r.nine);
        copy(a.begin(),a.end(),r.small);
        r.init();
        Screen screen{};
        screen.input=a;screen.actual=x;
        screen.solver=solver.get();
        screen.target=y;screen.rhs=targets(y);
        direct=mode==2;
        if(interval>0){
            int c=int(min({r.sets[0].size(),r.sets[1].size(),r.sets[2].size()}));
            first=int(I(first)*c/interval);last=int(I(last)*c/interval);need(last>first);
        }
        screen.run(0);
        cout<<"end "<<task<<" "<<graph<<" "<<first<<" "<<last<<" "<<screen.visits<<" "<<screen.survivors<<" "<<screen.fingerprint<<" "<<screen.squares;
        for(U v:so.stats)cout<<" "<<v;
        cout<<" "<<so.sxsum<<" "<<so.square<<endl;
        cerr<<"cpu "<<task<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
