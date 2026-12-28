// Check the order-three symmetry on the autocorrelation of a sign lift.
// Build the two systems by varying the signs, then interpolate on F_3.
// The code does not use a formula for a contribution from a pair of fibers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using u64=uint64_t;
using u32=uint32_t;
using Word=array<u64,9>;
using Packet=array<int,111>;
using List=vector<int>;
using Rows=vector<List>;
int power3[15]={1};
int mod(int x){x%=3;return x<0?x+3:x;}
int pop(u64 x){return __builtin_popcountll(x);}
Packet combine(Packet a,const Packet&b,int f=1){
    for(int i=0;i<111;i++)a[i]=mod(a[i]+f*b[i]);return a;
}
struct Inputs{
    Packet ref{};
    int number,sites,dof,mixed;
    vector<Packet> first,second,base;List origin,selected;
    void read(int which){
        number=which;int a[6][7],tag;
        for(int i=0;i<=which/2;i++){
            cin>>tag;assert(i==tag);
            for(auto&r:a)for(int&x:r)cin>>x;
        }
        int centers=0;
        for(int t=0;t<3;t++){
            int *b=a[3*(which&1)+t];ref[37*t]=b[6];
            for(int j=0;j<6;j++)for(int sign:{1,-1}){
                Packet u{},v{},w{};
                int d=(37+sign*(1<<j))%37,at=37*t+d;
                for(int k=0;k<3;k++,d=d*10%37){
                    int i=37*t+d;assert(!ref[i]);ref[i]=b[j];
                    u[i]=1;v[i]=k;w[i]=(k!=0);
                }
                if(abs(b[j])==1){
                    origin.push_back(at);
                    base.push_back(u);first.push_back(v);second.push_back(w);
                }
            }
            centers+=(abs(b[6])==1);
        }
        sites=origin.size();assert(sites<=30&&centers==2+(which&1));
        if(centers>2){ Packet a{};a[74]=1;base.push_back(a); }
        mixed=base.size();
        for(int i=0;i<111;i++)assert(abs(ref[i])==1||abs(ref[i])==3);
    }
    Word signs(const Packet&p)const{
        Word a{};
        for(int j=0;j<37;j++)for(int t=0;t<3;t++){
            int index=37*t+j,s=ref[index];u64 bit=u64(1)<<j;
            if(s<0){a[t]|=bit;a[t+3]|=bit;a[t+6]|=bit;}
            if(s*s==1)a[t+3*p[index]]^=bit;
        }
        return a;
    }
    static int corr(const Word&a,int r,int d){
        int unequal=0;
        for(int i=0;i<9;i++){
            u64 v=a[i];
            u64 rot=((v<<d)|(v>>(37-d)))&((u64(1)<<37)-1);
            unequal+=pop(rot^a[(i+r)%9]);
        }
        return 333-2*unequal;
    }
    // Entries 0..17 give the orbit sum. The rest give the first difference.
    List evaluate(const Packet&p,bool linear=false)const{
        auto a=signs(p);
        List r(36);int k=0;
        for(int h:{1,0})for(int j=h?11:5;j>=0;j--){
            int d=(37+(j>=6?-1:1)*(1<<(j%6)))%37;
            auto value=[&](int l){return linear?corr(a,h+3,l)-corr(a,h+6,l):corr(a,h,l);};
            int x=value(d),y=value(10*d%37),z=value(26*d%37);
            r[k]=mod(x+y+z);r[k+18]=mod(y-x);++k;
        }
        assert(k==18);
        return r;
    }
    vector<Packet> directions;
    void linear(){
        vector<Packet> b=first;b.insert(b.end(),second.begin(),second.end());
        assert(evaluate(Packet{},true)==List(36));
        int n=b.size();
        Rows G(36,List(n));
        for(int i=0;i<n;i++){
            auto y=evaluate(b[i],true);
            for(int j=0;j<36;j++)G[j][i]=y[j];
        }
        List piv;int t=0;
        for(int i=0;i<n;i++){
            int j=35;while(j>=t&&!G[j][i])--j;
            if(j<t){selected.push_back(i);continue;}
            swap(G[j],G[t]);int p=G[t][i];
            for(int&x:G[t])x=mod(x*p);
            for(int r=0;r<36;r++)if(r!=t){
                int m=G[r][i];
                for(int c=n-1;c>=i;c--)G[r][c]=mod(G[r][c]-m*G[t][c]);
            }
            piv.push_back(i);t++;
        }
        dof=selected.size()/2;
        assert(dof>=8&&dof<=12&&n-t==2*dof);
        for(int i=0;i<dof;i++)assert(selected[i]<sites&&selected[i+dof]==sites+selected[i]);
        for(int i:selected){
            Packet e=b[i];
            for(int j=0;j<t;j++)e=combine(e,b[piv[j]],-G[j][i]);
            directions.push_back(e);
        }
        for(auto&p:directions)assert(evaluate(p,true)==List(36));
        for(auto&p:base)assert(evaluate(p,true)==List(36));
    }
};
// Each field element is represented by two disjoint support sets.
struct Tr{
    u32 a=0,b=0;
    Tr operator-()const{return {b,a};}
    Tr operator+(Tr y)const{
        u32 both=(a|b)&(y.a|y.b);
        return {((a|y.a)&~both) | (b&y.b),
                ((b|y.b)&~both) | (a&y.a)};
    }
    Tr operator-(Tr y)const{return *this+-y;}
    Tr times(int t)const{return !t?Tr{}:t==1?*this:-*this;}
    bool any()const{return a|b;}
    void set(int i,int x){assert(x>=0&&x<=2);a|=u32(x==1)<<i;b|=u32(x==2)<<i;}
    int get(int i)const{return ((a>>i)&1)+2*((b>>i)&1);}
    static Tr unit(int j){return {1u<<j,0};}
};
struct Pair{
    Tr h,l;
    Pair operator+(Pair y)const{return {h+y.h,l+y.l};}
    Pair operator-(Pair y)const{return {h-y.h,l-y.l};}
    Pair times(int t)const{return {h.times(t),l.times(t)};}
    bool any()const{return h.any()||l.any();}
};
Tr lin(Tr v,const Tr*c){
    Tr s;
    for(u32 k=v.a;k;k&=k-1)s=s+c[__builtin_ctz(k)];
    for(u32 k=v.b;k;k&=k-1)s=s-c[__builtin_ctz(k)];
    return s;
}
Tr as_tr(int x){Tr t;for(int j=0;x;j++,x/=3)t.set(j,x%3);return t;}
struct Signs:Inputs{
    Pair q[24]{},s[24]{},B[24][24]{},E[24][31]{};
    Tr reversal[12]{};
    Pair obs(const Packet&p)const{
        List r=evaluate(p);Pair y;
        for(int j=0;j<18;j++){y.h.set(j,r[j]);y.l.set(j,r[18+j]);}
        return y;
    }
    void forms(){
        linear();
        assert(!obs(Packet{}).any());
        // Separate squares, linear coefficients, and bilinear terms.
        for(int i=0;i<mixed;i++){
            assert(!obs(base[i]).any()&&!obs(combine(base[i],base[i])).any());
            for(int j=0;j<i;j++)assert(!obs(combine(base[i],base[j])).any());
        }
        for(int i=0;i<2*dof;i++){
            auto& x=directions[i];
            Pair one=obs(x),two=obs(combine(x,x));
            q[i]=(one+two).times(2);s[i]=two-one;
            for(int j=0;j<i;j++)B[i][j]=B[j][i]=obs(combine(x,directions[j]))-one-q[j]-s[j];
            for(int j=0;j<mixed;j++){
                E[i][j]=obs(combine(x,base[j]))-one;
                if(i<dof)assert(!E[i][j].h.any());
            }
        }
        for(int i=0;i<dof;i++){
            for(int j=0;j<dof;j++){
                int u=origin[selected[j]^1],o=37*(u/37),x=0;
                for(int c:{1,10,26})x-=directions[dof+i][o+(c*u)%37];
                reversal[i].set(j,mod(x));
            }
        }
    }
    Pair polynomial(Tr u,int offset)const{
        Pair z;
        for(int i=0;i<dof;i++){
            int v=u.get(i);if(!v)continue;
            z=z+q[i+offset]+s[i+offset].times(v);
            for(int j=i+1;j<dof;j++)z=z+B[i+offset][j+offset].times(mod(v*u.get(j)));
        }
        return z;
    }
};

// Row reduction of the orbit sums, with pivots from the last site.
// D[j] maps an original right-hand side to a particular solution.
// Z[j] maps it to its residual on the rows without pivots.
struct Solve {
    Tr A[18]{},D[18]{},Z[18]{},G[31]{};
    Tr rhs[18]{};
    int rank=0,n=0;
    void work(const Tr *columns,int length){
        for(int i=0;i<18;i++){
            rhs[i]=-Tr::unit(i);
            for(int j=0;j<length;j++)A[i].set(j,columns[j].get(i));
        }
        int piv[18],free[31];
        for(int j=length-1;j>=0;j--){
            int i=rank;while(i<18&&!A[i].get(j))++i;
            if(i==18){free[n++]=j;continue;}
            if(i!=rank){swap(A[i],A[rank]);swap(rhs[i],rhs[rank]);}
            if(A[rank].get(j)==2){A[rank]=-A[rank];rhs[rank]=-rhs[rank];}
            for(int k=0;k<18;k++)if(k!=rank){
                int f=A[k].get(j);
                if(f){A[k]=A[k]-A[rank].times(f);rhs[k]=rhs[k]-rhs[rank].times(f);}
            }
            piv[rank++]=j;
        }
        for(int k=0;k<n;k++){
            G[k]=Tr::unit(free[k]);
            for(int j=0;j<rank;j++)G[k].set(piv[j],mod(-A[j].get(free[k])));
            assert(!lin(G[k],columns).any());
        }
        for(int j=0;j<18;j++){
            for(int i=0;i<rank;i++)D[j].set(piv[i],rhs[i].get(j));
            for(int i=rank;i<18;i++)Z[j].set(i,rhs[i].get(j));
        }
    }
};
struct Result{
    u64 choices=0,top=0,systems=0,tested=0,energy=0,hits=0,wide=0,key=0;
    u64 rk[19]{},free[32]{};
    void report(int label,int lo,int hi,int n,int M,int K){
        cout<<"report "<<label<<" "<<lo<<" "<<hi<<" "<<n<<" "<<M<<" "<<K<<" "<<choices<<" "<<top<<" "<<systems
            <<" "<<tested<<" "<<energy<<" "<<hits<<" "<<wide<<" "<<key;
        for(auto t:rk)cout<<" "<<t;
        for(auto t:free)cout<<" "<<t;
        cout<<endl;
    }
};
// Columns in the remaining system all have eighteen entries. Keep
// the pivot of highest index and eliminate the last column as a test.
// A field vector in this step uses the lower and upper 32 bits
// for entries +1 and -1, respectively. Swapping the halves negates.
inline u64 word(Tr v){return u64(v.a)|(u64(v.b)<<32);}
inline u64 flip(u64 x){return (x<<32)|(x>>32);}
inline u64 addword(u64 x,u64 y){
    u64 d=x^y;
    return (d&~flip(d))|flip(x&y);
}
inline u64 mulword(Tr v,const Tr* columns){
    u64 a=0,b=0;
    for(u32 k=v.a;k;k&=k-1)a=addword(a,word(columns[__builtin_ctz(k)]));
    for(u32 k=v.b;k;k&=k-1)b=addword(b,word(columns[__builtin_ctz(k)]));
    return addword(a,flip(b));
}
inline bool admits(const Tr* a,const Tr* b,int d,u64 rhs){
    u64 row[18]={};
    for(int i=d-1;i>=-1;i--){
        u64 v=i<0?rhs:addword(word(a[i]),word(b[i]));
        while(v){
            int bit=31-__builtin_clz(u32(v|(v>>32)));
            u64 w=row[bit];
            bool high=(v>>(bit+32)&1);
            if(!w){
                if(i<0)return false;
                row[bit]=high?v:flip(v);
                break;
            }
            v=addword(v,high?flip(w):w);
        }
    }
    return true;
}
struct Digit{
    Tr D[18],G[31];Pair o;
    void load(Tr *c,const Solve& S){
        for(int i=0;i<18;i++)D[i]=lin(S.D[i],c);
        for(int i=0;i<S.n;i++)G[i]=lin(S.G[i],c);
    }
    void update(const Digit&a,const Digit&b,int n){
        for(int i=0;i<18;i++)D[i]=a.D[i]+b.D[i];
        for(int i=0;i<n;i++)G[i]=a.G[i]+b.G[i];
        o=a.o+b.o;
    }
};
struct Check:Signs{
    int width,id;
    vector<Tr> args;
    vector<Pair> top;
    Result R;
    Digit tbl[2][729]{};
    Tr basis[31]{};
    bool deep=false;
    void start(int label){
        read(label);forms();
        width=dof/2;
        for(int i=0;i<power3[dof];i++){
            Tr x=as_tr(i);args.push_back(x);
            top.push_back(polynomial(x,0));
        }
    }
    Packet decode(Tr x,Tr y,Tr off){
        Packet z{};
        for(int i=0;i<dof;i++){
            z=combine(z,directions[i],x.get(i));
            z=combine(z,directions[i+dof],y.get(i));
        }
        for(int i=0;i<mixed;i++)if(off.get(i))z=combine(z,base[i],off.get(i));
        return z;
    }
    void last(int a,Tr u){
        if((R.tested&(R.tested-1))==0){
            auto z=decode(args[a],args[id],u);
            assert(!obs(z).any()&&evaluate(z,true)==List(36));
        }
        ++R.tested;
        auto z=decode(args[a],args[id],u);
        Word x=signs(z);
        int size=0;
        for(u64 h:x){int l=37-2*pop(h);size+=l*l;}
        if(size>585)return;
        ++R.energy;
        for(int s=166;s>0;s--)if(corr(x,s%9,s%37)!=corr(x,s%9,(10*s)%37))return;
        ++R.hits;
        cout<<"hit "<<number<<" "<<id<<" "<<a;
        for(u64 h:x)cout<<" "<<h;cout<<endl;
    }
    void list(int a,Tr u,int n){
        if(n==0){last(a,u);return;}
        Tr v=basis[--n];
        list(a,u-v,n);list(a,u,n);list(a,u+v,n);
    }
    void back(int a,Tr val,const Solve&S,const Tr*cols,Tr target){
        Solve T;
        T.work(cols,S.n);
        assert(!lin(target,T.Z).any());
        Tr off=lin(val,S.D)+lin(lin(target,T.D),S.G);
        ++R.systems;++R.free[T.n];
        R.key+=u64(7*S.rank+T.n+1)*u64(id+1)+a;
        if(T.n>11&&!deep){
            ++R.wide;cout<<"wide "<<number<<" "<<id<<" "<<a<<" "<<T.n<<endl;return;
        }
        for(int j=0;j<T.n;j++)basis[j]=lin(T.G[j],S.G);
        list(a,off,T.n);
    }
    void prepare(Tr b,Solve&S){
        Tr hi[31]{},lo[31]{};
        for(int i=0;i<dof;i++)if(b.get(i))for(int j=0;j<mixed;j++){
            auto d=E[i+dof][j].times(b.get(i));hi[j]=hi[j]+d.h;lo[j]=lo[j]+d.l;
        }
        S.work(hi,mixed);++R.rk[S.rank];
        tbl[0][0].o=polynomial(b,dof);
        tbl[0][0].load(lo,S);
        for(int i=0;i<dof;i++){
            Digit d{};Tr c[31];
            for(int j=0;j<mixed;j++)c[j]=E[i][j].l;
            d.load(c,S);
            for(int j=0;j<dof;j++)d.o=d.o+B[i][j+dof].times(b.get(j));
            Digit *t=tbl[i>=width];
            int m=power3[i>=width?i-width:i];
            for(int z=m;z<3*m;z++)t[z].update(t[z-m],d,S.n);
        }
    }
    void group(int index){
        id=index;
        Tr b=args[id],mirror=lin(b,reversal);
        u32 mask=(mirror.a^b.a)|(mirror.b^b.b);
        if(mask){
            int j=31-__builtin_clz(mask);
            if(mirror.get(j)<b.get(j))return;
        }
        int stride=id?power3[__builtin_ctz(b.a|b.b)]:power3[dof];
        Solve S;prepare(b,S);
        Tr cols[31]{};
        int g=power3[width];
        for(int end=stride;end<=power3[dof];end+=stride*3)for(int a=end-1;a>=end-stride;--a){
            if(!a&&!id)continue;
            ++R.choices;
            auto&l=tbl[0][a%g];auto&r=tbl[1][a/g];
            auto q=top[a]+l.o+r.o;
            if(S.rank!=18&&lin(q.h,S.Z).any())continue;
            ++R.top;
            u64 rhs=addword(word(q.l),addword(mulword(q.h,l.D),mulword(q.h,r.D)));
            if(admits(l.G,r.G,S.n,rhs)){
                for(int i=0;i<S.n;i++)cols[i]=l.G[i]+r.G[i];
                Tr z=q.l+lin(q.h,l.D)+lin(q.h,r.D);
                assert(rhs==word(z));
                back(a,q.h,S,cols,z);
            }
        }
    }
};
int main(int argc,char**argv){
    assert(argc>=4);
    for(int i=1;i<15;i++)power3[i]=3*power3[i-1];
    Check x;x.start(atoi(argv[1]));x.deep=argc>4;
    int a=atoi(argv[2]),b=atoi(argv[3]);assert(0<=a&&a<b&&b<=power3[x.dof]);
    cerr<<"setup "<<double(clock())/CLOCKS_PER_SEC<<endl;
    if(argc==6&&string(argv[4])=="control"){
        u64 k=strtoull(argv[5],nullptr,10);Tr off{};
        for(int j=0;j<x.mixed;j++,k/=3)off.set(j,k%3);
        assert(!k);x.id=0;x.last(0,off);assert(x.R.hits==1);
        return 0;
    }
    for(int j=b-1;j>=a;j--)x.group(j);
    x.R.report(x.number,a,b,x.sites,x.mixed,x.dof);
    cerr<<"elapsed "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
