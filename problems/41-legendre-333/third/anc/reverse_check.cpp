// Independent enumeration. Columns encode functions of the free coordinates.
// Polynomial coefficients come from differences of actual sign lag counts.
// We use the inverse of the order-three generator in changes.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
int pop(U x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctzll(x);}
struct F{
    U a=0,b=0;
    U support()const{return a|b;}
    int get(int i)const{return int((a>>i)&1)-int((b>>i)&1);}
    F negative()const{return {b,a};}
    void set(int i,int v){
        assert(!get(i));
        int x=(v+6)%3;
        if(x==1)a|=U(1)<<i;
        if(x==2)b|=U(1)<<i;
    }
    F operator+(const F&t)const{
        U a0=~support(),b0=~t.support();
        return {(a&b0)|(t.a&a0)|(b&t.b),(b&b0)|(t.b&a0)|(a&t.a)};
    }
    F operator-(const F&t)const{return *this+t.negative();}
    F& inc(const F&t,int v){
        if(v==1)*this=*this+t;
        else if(v== -1)*this=*this-t;
        else assert(v==0);
        return *this;
    }
};
F unit(int i){return {U(1)<<i,0};}
F load(){F a;cin>>a.a>>a.b;assert(cin&&!(a.a&a.b));return a;}
int const N=44,R=36;
struct Relation {
    F rhs[R],used[R];
    vector<F> free;
    void insert(F v,F w){
        while(v.support()){
            int k=bit(v.support()),a=v.get(k);
            if(!rhs[k].support()){
                rhs[k]=a==1?v:v.negative();
                used[k]=a==1?w:w.negative();
                return;
            }
            v.inc(rhs[k],-a);w.inc(used[k],-a);
        }
        free.push_back(w);
    }
};
struct Search {
    int m,n,d,idx[44],t[44];
    static constexpr int limit=41;
    F K[N],J[N],aff[N][N],quadratic[N][N],shift[9];
    F X,S,cols[N];
    int pos[N],outside[N],weight,which,base;
    U skew,all,pay,joint,other;
    long long inputs=0,hits=0,small=0,trials=0,num[9]{},scores[42]{};
    using Values=array<F,25>;
    Values table[11][81];
    int address(F y,int s){
        int a=0;
        for(int i=s+3;i>=s;i--)a=a*3+(y.get(i)+3)%3;
        return a;
    }
    void read(){
        cin>>n>>m;assert(cin&&((m==39&&n==15)||(m==40&&n==14)));
        skew=(U(1)<<n)-1;all=(U(1)<<m)-1;d=m-18;
        for(int i=0;i<m;i++){
            cin>>t[i];
            for(int k=0;k<9;k++)shift[k].set(i,-((k/3*t[i]+(i>=n?k%3:0))%3));
        }
        for(int i=0;i<d;i++)cin>>idx[i];
        for(int i=0;i<d;i++)K[i]=load();
        for(int i=0;i<d;i++)J[i]=load();
        for(int i=0;i<d;i++)for(int j=0;j<d;j++){
            assert(K[i].get(idx[j])==(i==j));
            assert(!J[i].get(idx[j]));
        }
        for(int i=0;i<2*d;i++){
            for(int j=0;j<d+2;j++)aff[i][j]=load();
            for(int j=0;j<=i;j++)quadratic[i][j]=load();
        }
        for(int i=0;i<2*d;i+=4)for(int j=0;j<81;j++){
            int c=j;
            for(int k=i;k<min(i+4,2*d);k++,c/=3){
                int h=c%3;h=h==2?-1:h;
                for(int l=0;l<d+2;l++)table[i/4][j][l].inc(aff[k][l],h);
            }
        }
    }
    void back(int j,F v,const vector<F>&dep,F y){
        if(j==int(dep.size())){
            if(!v.get(0)||!v.get(1)||v.get(d+2)!=1)return;
            trials++;
            cout<<"trial "<<which<<" "<<y.a<<" "<<y.b<<" "<<v.a<<" "<<v.b<<"\n";
            return;
        }
        for(int k=-1;k<=1;k++){F z=v;z.inc(dep[j],k);back(j+1,z,dep,y);}
    }
    void test(F p,int dist){
        num[which]++;scores[dist]++;hits++;
        F y=X;
        for(int j=0;j<d;j++)y.set(d+j,p.get(idx[j]));
        Values w{};
        for(int i=0;i<2*d;i+=4){
            auto &z=table[i/4][address(y,i)];
            for(int j=0;j<d+2;j++)w[j]=w[j]+z[j];
        }
        F q;
        for(U x=y.support();x;x&=x-1){
            int i=bit(x),a=y.get(i);
            F tmp;
            for(U k=y.support()&((U(2)<<i)-1);k;k&=k-1){
                int j=bit(k);tmp.inc(quadratic[i][j],y.get(j));
            }
            q.inc(tmp,a);
        }
        // A relation has the form Q + z_0 L + z_1 T + sum z_j M_j = 0.
        Relation r;
        for(int j=0;j<d+2;j++)r.insert(w[j],unit(j));
        r.insert(q,unit(d+2));
        if(!r.free.empty()){small++;back(0,{},r.free,y);}
    }
    void enumerate(int j,F p,int remaining){
        int extra=pop(p.support()&pay)+pop(p.support()&joint);
        if(extra<=remaining)test(p+shift[which],base+3*(pop(p.support()&other)+pop(p.support()&other&skew)));
        for(int i=j;i<d;i++)if(outside[i]<=remaining){
            enumerate(i+1,p+cols[i],remaining-outside[i]);
            enumerate(i+1,p-cols[i],remaining-outside[i]);
        }
    }
    // Choose information coordinates of ker L. First fix the anchor,
    // then use as many coordinates outside the support of S as possible.
    void process(F s,F x,int charge){
        inputs++;
        X=x;S=s;weight=charge;other=all^s.support();
        int anchor=idx[bit(x.support())];assert(s.get(anchor));
        F m0;
        for(int j=0;j<d;j++){m0.inc(J[j],x.get(j));cols[j]=K[j];}
        pay=other;int done=0;
        auto select=[&](int k){
            int l=done;
            while(l<d&&!cols[l].get(k))l++;
            if(l==d)return;
            swap(cols[done],cols[l]);
            if(cols[done].get(k)==-1)cols[done]=cols[done].negative();
            F v=cols[done];
            for(int i=0;i<d;i++)if(i!=done)cols[i].inc(v,-cols[i].get(k));
            pos[done]=k;outside[done]=s.get(k)?0:1+(k<n);
            pay&=~(U(1)<<k);done++;
        };
        select(anchor);
        for(int i=0;i<m&&done<d;i++)if(!s.get(i))select(i);
        for(int i=0;i<m&&done<d;i++)if(i!=anchor&&s.get(i))select(i);
        assert(done==d&&pos[0]==anchor);
        joint=pay&skew;
        for(int k=0;k<9;k++){
            int a=k/3,b=k%3;
            base=2*charge+2*(a!=0)+((a+b)%3!=0)+(a!=b);
            if(base>limit)continue;
            which=k;
            // The anchor belongs to the uncharged positions but must
            // have p=0, so (p-shift)[anchor] must be -shift[anchor].
            F v=m0-shift[k];
            for(int j=0;j<d;j++)v.inc(cols[j],-v.get(pos[j]));
            v.inc(cols[0],-shift[k].get(anchor));
            assert((v+shift[k]).get(anchor)==0);
            enumerate(1,v,(limit-base)/3);
        }
    }
    struct Pair{F u,x;};
    vector<Pair> generate(int a,int b){
        vector<Pair> z(1);
        for(int i=a;i<b;i++){
            int n=z.size();z.resize(n*3);
            for(int j=0;j<n;j++){
                z[j+n]={z[j].u+K[i],z[j].x+unit(i)};
                z[j+2*n]={z[j].u-K[i],z[j].x-unit(i)};
            }
        }
        return z;
    }
    void run(int a,int b){
        auto first=generate(0,11),second=generate(11,d);
        assert(0<=a&&a<b&&b<=int(second.size()));
        vector<Pair> half;
        for(auto x:first)if(!x.x.support()||x.x.get(bit(x.x.support()))==1)half.push_back(x);
        for(int i=a;i<b;i++)for(auto z:half){
            F s=z.u+second[i].u;
            int w=pop(s.support())+pop(s.support()&skew);
            if(w>limit/2||!w)continue;
            F x=z.x+second[i].x;
            if(x.get(bit(x.support()))==1)process(s,x,w);
        }
        cout<<"scores";for(auto z:scores)cout<<" "<<z;cout<<"\n";
        cout<<"actions";for(auto z:num)cout<<" "<<z;cout<<"\n";
        cout<<"done "<<a<<" "<<b<<" "<<inputs<<" "<<hits<<" "<<small<<" "<<trials<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==3);ios::sync_with_stdio(false);
    clock_t t=clock();Search q;q.read();q.run(atoi(argv[1]),atoi(argv[2]));
    cerr<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
}
