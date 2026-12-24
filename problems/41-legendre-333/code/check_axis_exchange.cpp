// Direct character inversion and variation on initial endpoints for the residual exchange group.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <set>
#include <numeric>
#include <ctime>
using namespace std;

using M=uint64_t;
#define require(a) do{if(!(a)){cerr<<"Failure "<<__LINE__<<" "<<#a<<endl;exit(2);}}while(false)
static constexpr M unit(int i){return M(1)<<i;}
static constexpr M all=unit(37)-1;
static constexpr int q=262145;
static inline int wt(M u){return __builtin_popcountll(u);}
static int parity(M u){return __builtin_parityll(u);}
static inline int low(M u){return __builtin_ctzll(u);}
static M reverse37(M w){
#if defined(__clang__)
    return (w&1)|(__builtin_bitreverse64(w&~M(1))>>26);
#else
    M x=w&1;
    for(int i=1;i<37;i++)x|=((w>>i)&1)<<(37-i);
    return x;
#endif
}
static M left37(M a,int d){return (a<<(d%37)&all)|(a>>(37-d%37));}
static int at(M w,int k){return w>>k&1;}

// Polynomial-basis arithmetic modulo 1+X+...+X^36.
static M product(M a,M b){
    M t=0;
    for(;b;b>>=1){
        if(b&1)t^=a;
        a<<=1;
        if(a>>36)a^=all;
    }
    return t;
}
static M power(M a,M n){
    M x=1;
    while(n){
        if(n&1)x=product(x,a);
        n>>=1;a=product(a,a);
    }
    return x;
}
struct Layer {
    M x=0,y=0,z=0;
    void to(int i,int j,int value){
        if(value)(i==0?x:i==3?y:z)^=unit(j);
    }
};
static vector<Layer> h(q),l(q);
static vector<int> seeds,per(q);

static int trace(M a){return parity(a>>1);}
static void setup(){
    M gen=78797431493ULL;
    if(gen>>36)gen^=all;
    require(power(gen,q)==1);
    for(int p:{5,13,37,109})require(power(gen,q/p)!=1);
    M w=0;
    for(int i=1;i<=18;i++)w^=power(2,i*i%37);
    require(w!=1&&power(w,3)==1);
    M z=0;
    for(int n=2;n<100;n++){
        M v=power(n,(unit(36)-1)/9);
        if(power(v,3)==w){z=v;break;}
    }
    require(z&&power(z,9)==1);
    for(int i=0;i<q;i++)if(!per[i]){
        vector<int> cycle{i};
        while(cycle.back()*2%q!=i)cycle.push_back(cycle.back()*2%q);
        require(cycle.size()<=36);
        seeds.push_back(*min_element(cycle.begin(),cycle.end()));
        for(int a:cycle)per[a]=int(cycle.size());
    }
    require(seeds.size()==7287);
    for(int d:{3,9}){
        M c=d==3?w:z;
        auto& vals=d==3?l:h;
        Layer basis[36]{};
        for(int i:{0,3,1})for(int j=0;j<37;j++){
            M a=product(power(c,i),power(2,j));
            M p=0;
            set<int> group;
            for(int k:{1,112,223})for(int sign:{1,-1})group.insert((333+sign*k)%(37*d));
            require(int(group.size())==(d==3?2:6));
            for(int k:group)p^=power(a,k);
            for(int k=0;k<36;k++)basis[k].to(i,j,trace(product(p,unit(k))));
        }
        M t=1;
        for(int a=0;a<q;a++){
            auto& v=vals[a];
            for(M k=t^1;k;k&=k-1){
                auto& b=basis[low(k)];v.x^=b.x;v.y^=b.y;v.z^=b.z;
            }
            t=product(t,gen);
        }
        require(t==1);
    }
    cerr<<"omega "<<w<<" ninth "<<z<<" generator "<<gen<<endl;
}
struct Class {
    M d,e;
    Class shift(int t)const{return {left37(d,t),left37(e,t)};}
    M same(Class x)const{return all^((x.d^d)|(x.e^e));}
    int color(int j)const{return at(d,j)+2*at(e,j);}
};
struct Form {
    Class site[9];
    Form(int i,int j){
        M a=l[i].x^h[j].x^all^1,b=l[i].y^h[j].y^all,c=l[i].z^h[j].z^all;
        site[0]={a,a};
        for(int r=1;r<=4;r++){
            M f=r==3?b:r%3==1?c:reverse37(c);
            site[r]={f,reverse37(f)};
            site[9-r]={site[r].e,f};
        }
    }
    void verify()const{
        int w=0;
        for(int r=0;r<9;r++){
            require(site[r].e==site[(9-r)%9].d);
            require(reverse37(site[r].e)==site[r].d);
            w+=wt(site[r].d);
        }
        require(w%2==0);
        for(int u=0;u<9;u++){
            M x=0;
            for(int r=0;r<9;r++)for(M v=site[r].d;v;v&=v-1)x^=left37(site[(u-r+9)%9].e,low(v));
            require(x==(all^(u==0)));
        }
    }
    M tag()const{return site[0].d*1000003+site[3].d*1000000007+site[1].d;}
};
// A pair (a,b) represents a*w+b*w^2 with w^2+w+1=0.
// The edge matrix acts on columns. Keep images and preimages together.
struct Vec {
    M a,b;
    Vec timesW()const{return {b,a^b};}
    Vec timesV()const{return {a^b,a};}
    Vec operator^(Vec t)const{return {a^t.a,b^t.b};}
};
struct Column {
    Vec image,origin;
};
struct Space {
    Vec basis[37];
    int nullity=0;
    void reduce(Column* c){
        int rem=37;
        for(int i=36;i>=0;i--){
            int k=0;
            while(k<rem&&!at(c[k].image.a|c[k].image.b,i))k++;
            if(k==rem)continue;
            Column t=c[k];
            c[k]=c[--rem];
            if(!at(t.image.a,i))t={t.image.timesW(),t.origin.timesW()};
            else if(!at(t.image.b,i))t={t.image.timesV(),t.origin.timesV()};
            auto r=t.image.timesW(),s=t.origin.timesW();
            auto u=t.image.timesV(),v=t.origin.timesV();
            for(int j=0;j<rem;j++){
                auto& a=c[j];
                M x=-M(at(a.image.a,i)),y=-M(at(a.image.b,i));
                a.image.a^=(r.a&x)^(u.a&y);
                a.image.b^=(r.b&x)^(u.b&y);
                a.origin.a^=(s.a&x)^(v.a&y);
                a.origin.b^=(s.b&x)^(v.b&y);
            }
        }
        nullity=rem;
        for(int i=0;i<rem;i++){
            require(!c[i].image.a&&!c[i].image.b);
            basis[i]=c[i].origin;
        }
    }
    void make(const Form& f){
        Column c[37];
        M m[4][3]{};
        for(int k=0;k<4;k++)for(int t=0;t<3;t++){
            auto p=f.site[(9-3*t)%9];
            m[k][t]=(k&1?p.d:all^p.d)&(k&2?p.e:all^p.e);
        }
        for(int y=0;y<37;y++){
            auto b=m[f.site[1].color(y)];
            M a=left37(b[0]^b[1],y)^unit((37-2*y%37)%37);
            M d=left37(b[0]^b[2],y);
            c[y]={{a,d},{unit(y),unit(y)}};
        }
        reduce(c);
    }
    bool contains(int n,Vec v,int low,int high)const{
        if(n==nullity){int e=wt(v.a|v.b);return e>=low&&e<=high;}
        Vec t=basis[n++];
        if(contains(n,v,low,high)||contains(n,v^t,low,high))return true;
        return (v.a|v.b)&&(contains(n,v^t.timesW(),low,high)||contains(n,v^t.timesV(),low,high));
    }
    bool retain(const Form& f)const{
        if(!nullity)return false;
        M both=f.site[3].d^f.site[0].d,other=f.site[6].d^f.site[0].d;
        int eq=wt((both&other)&(unit(19)-2)),odd=wt((both^other)&(unit(19)-2));
        int center=both&1;
        // Each opposite pair of triplets contributes 0..4, 2..4, or exactly 3.
        int minWeight=(167-(72-odd+2-center)+3)/4;
        int maxWeight=(167-(3*odd+2*eq+center))/4;
        return contains(0,{},minWeight,maxWeight);
    }
};

constexpr M positive=unit(19)-2;
struct Eq {
    M x,y;
};
struct System {
    Eq m[100],lead[92]{};
    int n=0,free=0;
    M base[9]{};
    void add(M s,M t,M v,int rhs){
        m[n++]={v|(M(rhs&1)<<37),t|((s&positive)<<36)};
    }
    void setup(const Form& f){
        for(int i:{6,2,5,8})base[i]=f.site[i].d^f.site[i].e;
        for(int c=0;c<4;c++){
            auto setFor=[&](int i){
                auto p=f.site[i];
                return (c&1?p.d:all^p.d)&(c&2?p.e:all^p.e);
            };
            M s=setFor(0)&positive,t=setFor(3),v=setFor(1);
            if(!c||c==3){
                int h=wt(s)+wt(t)+wt(v)*3;
                if(c)require(h%2==0);
                else base[0]=h%2;
                add(s,t,v,h/2);
            }
            if(c){
                if(v)add(0,0,unit(63-__builtin_clzll(v)),0);
                else if(t)add(0,unit(63-__builtin_clzll(t)),0,0);
                else if(s)add(unit(63-__builtin_clzll(s)),0,0,0);
            }
        }
    }
    // For each color count matching edges starting at every site,
    // then remove the unique edge joining opposite sites.
    template<int r>void edges(const Form& f){
        for(int t=(r?36:18);t>=(r?0:1);t--){
            M v[9];int F=0;
            for(int a=0;a<9;a++){
                int b=(r+a)%9;
                M match=f.site[a].same(f.site[b].shift(37-t));
                v[a]=match;
                F+=wt(match)-2*wt(match&(base[a]^left37(base[b],37-t)));
            }
            int x=r*4%9,y=t*18%37;
            require(at(v[x],y)&&!((F+1)&3));
            v[x]^=unit(y);
            M s=v[0]^reverse37(v[0]),u=v[3]^reverse37(v[6]);
            M w=v[1]^v[4]^v[7]^reverse37(v[2]^v[5]^v[8]);
            add(s,u,w,(F+1)/4);
        }
    }
    bool make(const Form& f){
        setup(f);
        edges<8>(f);edges<6>(f);edges<0>(f);
        int left=n;
        for(int i=91;i>=0;i--){
            int k=left-1,bit=i>=37?i-37:i;
            if(i>=37){while(k>=0&&!at(m[k].y,bit))k--;}
            else {while(k>=0&&!at(m[k].x,bit))k--;}
            if(k<0){free++;continue;}
            Eq p=lead[i]=m[k];
            m[k]=m[--left];
            if(i>=37){
                for(int a=0;a<left;a++){
                    M test=-M(at(m[a].y,bit));
                    m[a].x^=p.x&test;
                    m[a].y^=p.y&test;
                }
            }else{
                for(int a=0;a<left;a++){
                    M test=-M(at(m[a].x,bit));
                    m[a].x^=p.x&test;
                }
            }
        }
        require(left==n-92+free);
        for(int i=0;i<left;i++){
            require(!m[i].y&&!(m[i].x&all));
            if(m[i].x)return false;
        }
        return true;
    }
    Eq assign(int a){
        Eq v{unit(37),0};
        for(int i=0;i<92;i++){
            int d;
            if(lead[i].x|lead[i].y)d=parity((v.x&lead[i].x)^(v.y&lead[i].y));
            else{d=a&1;a>>=1;}
            if(i<37)v.x|=M(d)<<i;
            else v.y|=M(d)<<(i-37);
        }
        require(!a);
        v.x&=all;
        return v;
    }
};
struct Ledger {
    M total=0,dist[10]{},retained=0,solvable=0,dimension=0,visits=0,balanced=0,lag111=0,failed=0,first=0,second=0;
    void record(int i){
        cout<<"record "<<i<<" "<<i+1<<" "<<total;
        for(M x:dist)cout<<" "<<x;
        for(M x:{retained,solvable,dimension,visits,balanced,lag111,failed,first,second})cout<<" "<<x;
        cout<<" 0"<<endl;
    }
    void evaluate(M* p,const Form&f,bool control){
        int count=0,other=0;
        for(int r=0;r<9;r++){
            count+=wt(p[r]);
            other+=wt(f.site[r].d^p[r]);
        }
        if(!control&&(count!=166||other!=166))return;
        int a[666],b[666],sa=0,sb=0;
        for(int i=0;i<333;i++){
            int r=i%9,j=i%37;
            a[i+333]=a[i]=1-2*at(p[r],j);
            b[i+333]=b[i]=1-2*at(p[r]^f.site[r].d,j);
            sa+=a[i];sb+=b[i];
        }
        auto value=[&](int k){
            int x=0;
            for(int i=0;i<333;i++)x+=a[i]*a[i+k]+b[i]*b[i+k];
            return x;
        };
        require(sa==333-2*count&&sb==333-2*other);
        if(control){
            for(int i=1;i<333;i++){
                require((value(i)+2)%16==0);
                int r=i%9,j=i%37;
                require(a[i]*b[i]==1-2*at(f.site[r].d,j));
                require(a[i]*b[333-i]==1-2*at(f.site[r].e,j));
            }
        }
        if(sa!=1||sb!=1)return;
        balanced++;
        if(value(111)!=-2)return;
        lag111++;
        for(int k=1;k<333;k++)if(value(k)!=-2){
            failed+=k;
            require(k<=166);
            return;
        }
        cout<<"solution"<<endl;
        for(auto x:{a,b}){
            for(int i=0;i<333;i++)cout<<(x[i]>0?'+':'-');
            cout<<endl;
        }
        exit(7);
    }
    void check(const Form& f,bool control){
        total++;
        first+=f.tag();second+=f.tag()*f.tag();
        if(control&&total%127==1)f.verify();
        Space u;
        u.make(f);
        int z=u.nullity;
        require(z<10);
        dist[z]++;
        if(!u.retain(f))return;
        retained++;
        System s;
        if(!s.make(f))return;
        solvable++;
        int size=s.free+2*z;
        require(size<28);
        dimension=max(dimension,M(size));
        for(int h=0;h<(1<<s.free);h++){
            Eq w=s.assign(h);
            M p[9]{};
            M pos=(w.y>>36)&positive;
            p[0]=pos|reverse37(pos)|s.base[0];
            p[3]=w.y&all;p[6]=reverse37(p[3])^s.base[6];
            Vec e{};
            for(int j=0;j<(1<<(2*z));j++){
                if(j){
                    int k=low(j);
                    Vec b=u.basis[k/2];
                    e=e^((k&1)?b.timesW():b);
                }
                p[1]=w.x^e.a^e.b;
                p[4]=w.x^e.a;
                p[7]=w.x^e.b;
                for(int k:{2,5,8})p[k]=s.base[k]^reverse37(p[9-k]);
                visits++;
                evaluate(p,f,control&&(visits<=256||visits%16001==0));
            }
        }
    }
};
int main(int argc,char**){
    ios::sync_with_stdio(false);
    setup();
    cout<<"catalogue "<<q<<" "<<seeds.size()<<endl;
    int n,b;
    while(cin>>n>>b){
        require(n+1==b&&n>=0&&b<=int(seeds.size()));
        Ledger v;
        int i=seeds[n];auto start=clock();
        for(int j=q-1;j>=0;j--){
            if(per[i]!=36){
                if(lcm(per[i],per[j])!=36)continue;
                int t=j;
                do{t=t*int64_t(unit(per[i]))%q;}while(t>j);
                if(t!=j)continue;
            }
            Form f(i,j);
            v.check(f,argc>1);
        }
        v.record(n);
        cerr<<"time "<<n<<" "<<b<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    require(cin.eof());
}
