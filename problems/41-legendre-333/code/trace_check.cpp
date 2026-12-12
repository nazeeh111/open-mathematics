// Independent period screening by ordinary integer autocorrelation, traces
// on cyclic groups and Newton's identities. No period-basis multiplication.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Z=int64_t;
using Wide=__int128_t;
using Vec=array<Z,111>;
using Orbit=array<int,4>;
using Profile=array<int,12>;
static int lg[37];
static void need(bool b){if(!b){cerr<<"trace check failed\n";exit(1);}}
static Vec expand(Profile x){
    Vec a{};
    for(int j=0;j<111;++j) {
        Z s=j%37?x[4*(j%3)+lg[j%37]%4]:(j%3?-1:3);
        a[j]=(s-1)/2;
    }
    return a;
}
static Vec score(Vec a){
    Vec out={};
    out[0]=167;
    for(int j=0;j<111;++j)for(int i=0;i<111;++i)
        out[j]-=a[i]*a[(i+j)%111];
    return out;
}
static Vec canonical(const Vec& v){
    Vec w=v,r=v;
    // 76 mod 111 is 1 mod 3, 2 mod 37.
    for(int k=1;k<4;++k){
        Vec t;
        for(int i=0;i<111;++i)t[i]=w[76*i%111];
        r=min(r,t);w=t;
    }
    return r;
}
// Sum of Fourier dot products in an exact-order stratum, divided by 18.
static Z moment(const Vec& a,const Vec& b,bool mixed){
    auto eval=[&](int d) {
        Wide x=0;
        for(int r=0;r<d;++r){
            Wide y=0,z=0;
            for(int j=r;j<111;j+=d){y+=a[j];z+=b[j];}
            x+=y*z;
        }
        return x*d;
    };
    Wide ans=eval(37)-eval(1);
    if(mixed)ans=eval(111)-eval(3)-ans;
    need(ans%18==0 && ans/18==Z(ans/18));
    return Z(ans/18);
}
static Z field_norm(const Vec& v,bool mixed){
    Vec e={1},vv{};
    Z p[5]={0,moment(v,e,mixed),moment(v,v,mixed),0,0};
    if(mixed){
        for(int i=0;i<111;++i)for(int j=0;j<111;++j) vv[(i+j)%111]+=v[i]*v[j];
        p[3]=moment(v,vv,true); p[4]=moment(vv,vv,true);
    }
    Z c[5]={1};
    int d=mixed?4:2;
    for(int i=1;i<=d;++i) {
        Wide u=0;
        for(int j=1;j<=i;++j)u+=(j%2?1:-1)*(Wide)p[j]*c[i-j];
        need(u%i==0 && u/i==Z(u/i));
        if(u<=0)return 0;
        c[i]=Z(u/i);
    }
    return c[d];
}
static int force(Z n,int dim){
    int k=9;
    for(Z p=2;n>1;++p) {
        if(p*p>n)p=n;
        if(n%p)continue;
        int e=0;
        do{n/=p;++e;}while(n%p==0);
        if(p==3)continue;
        need(p!=37);
        int x=1,f=0,d=0,inter=0;
        bool self=false;
        do {
            x=int(x*p%dim);++d;
            if(x==dim-1)self=true;
            bool plus=dim==37 || x%3==1,minus=dim==37 || x%3==2;
            int y=x%37;
            for(int t=1;t<=9;++t) {
                if(plus && y==1){++inter;if(!f)f=d;}
                if(minus && y==36 && !f)f=d;
                y=y*16%37;
            }
        }while(x!=1);
        need(f && e%f==0);
        if(self && (e/f)%2)return 0;
        if(!self)k=min(k,inter);
    }
    return k;
}
static array<int,37> expand37(const Profile& v){
    array<int,37> y={1};
    for(int j=1;j<=36;++j)y[j]=v[lg[j]%12];
    return y;
}
static bool fit(const Profile& b,const Profile& m){
    auto x=expand37(m),y=expand37(b);
    for(int j=0;j<=18;++j){
        int s=0;
        for(int i=0;i<37;++i)s+=x[i]*x[(i+j)%37]+y[i]*y[(i+j)%37];
        if(s!=(j?-18:650))return false;
    }
    return true;
}
static Profile pure(const Profile& x){
    Profile a{};
    for(int j=0;j<12;++j)a[j]=x[j%4]+x[4+j%4]+x[8+j%4];
    return a;
}
// Exceptional pure complement via a different modular sieve at p=137.
// Use a root of X^3-26X^2+101X-1 in F_(137^3).
using F=array<int,3>;
static F mul137(F a,F b) {
    int t[5]={};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)t[i+j]+=a[i]*b[j];
    for(int i=4;i>=3;--i){
        t[i-1]+=26*t[i]; t[i-2]-=101*t[i]; t[i-3]+=t[i];
    }
    F c{};
    for(int i=0;i<3;++i)c[i]=(t[i]%137+137)%137;
    return c;
}
static int per[12];
static void prepare(){
    for(int j=0;j<137;++j)need((j*j*j-26*j*j+101*j-1)%137!=0);
    F root{0,1,0},z{1,0,0};
    F s[12]={};
    for(int i=1;i<=37;++i) {
        z=mul137(z,root);
        if(i<37)for(int j=0;j<3;++j)s[lg[i]%12][j]+=z[j];
    }
    need(z==F{1,0,0});
    for(int i=0;i<12;++i){
        need(s[i][1]%137==0&&s[i][2]%137==0);
        per[i]=s[i][0]%137;
    }
    for(int d=0;d<12;d+=2){
        int u=613;
        for(int i=0;i<12;++i)u+=((i&1)?-19:-15)*per[(i+d)%12];
        need(u%137==0);
    }
}
static set<Profile> special_profiles(){
    prepare();
    Profile a{};
    for(int i=0;i<12;++i)a[i]=(i%2)?1:-1;
    set<Profile> out;
    for(int mask:{0,2}){ // Shift by 2 cycles six of the orientations; two alternate.
        vector<pair<Z,int>> left;
        int total=0,passed=0;
        for(int side=0;side<2;++side) {
            for(int code=0;code<1000000;++code){
                Profile b{};
                int z=code,sum=0,n=0;
                for(int j=0;j<6;++j) {
                    int x=2*(z%10)-9;
                    z/=10;sum+=x;n+=x*x;b[6*side+j]=x;
                }
                if(n>198)continue;
                Z key=(side?-sum:sum)+54;
                key=205*key+(side?204-n:n);
                for(int k=0;k<3;++k){
                    int s=2*k+6*((mask>>k)&1),u=side?1:0;
                    for(int j=6*side;j<6*side+6;++j)u+=b[j]*per[(j+s)%12];
                    if(side)u=-u;
                    key=137*key+(u%137+137)%137;
                }
                if(!side){left.emplace_back(key,code);continue;}
                auto it=lower_bound(left.begin(),left.end(),make_pair(key,0));
                for(;it!=left.end()&&it->first==key;++it) {
                    ++total;
                    z=it->second;
                    for(int j=0;j<6;++j){b[j]=2*(z%10)-9;z/=10;}
                    if(fit(b,a)){
                        ++passed;
                        for(int k=0;k<6;++k){out.insert(b);rotate(b.begin(),b.begin()+2,b.end());}
                    }
                }
            }
            if(!side)sort(left.begin(),left.end());
        }
        cout<<"mod137 "<<mask<<" matches "<<total<<" exact "<<passed<<"\n";
    }
    return out;
}
static set<Profile> partners(Profile a,const set<Profile>& extra){
    Profile m=pure(a);
    set<Profile> out;
    if(force(field_norm(score(expand(a)),false),37)==3) {
        for(auto b:extra){
            for(int i=0;i<12;++i){
                if(fit(b,m))out.insert(b);
                rotate(b.begin(),b.begin()+1,b.end());
            }
        }
        return out;
    }
    for(int i=-9;i<=9;i+=2)for(int j=-9;j<=9;j+=2)for(int k=-9;k<=9;k+=2){
        int l=-i-j-k;
        if(abs(l)>9)continue;
        Profile b={i,j,k,l,i,j,k,l,i,j,k,l};
        if(fit(b,m))out.insert(b);
    }
    return out;
}
int main(){
    for(int i=0,j=1;i<36;++i,j=2*j%37)lg[j]=i;
    auto extra=special_profiles();
    need(extra.size()==10);
    vector<Orbit> block;
    for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2)
        if(abs(a+b+c)<=3)block.push_back({a,b,c,-a-b-c});
    need(block.size()==44);
    set<Vec> targets,seen;
    map<Vec,set<Z>> exceptional;
    int positive=0,survive=0;
    for(auto u:block)for(auto v:block)for(auto w:block) {
        Profile a{};
        for(int i=0;i<4;++i){a[i]=u[i];a[i+4]=v[i];a[i+8]=w[i];}
        Vec q=canonical(score(expand(a)));
        if(!seen.insert(q).second)continue;
        Z n=field_norm(q,false);
        if(!n)continue;
        Z k=field_norm(q,true);
        if(!k)continue;
        ++positive;
        int d=force(n,37),h=force(k,111);
        if(!h||!d||h==9)continue;
        need((d==9 || (d==3 && n==24797)));
        if(d==3){
            auto m=pure(a);
            for(int i=0;i<12;++i)need(m[i]==m[0]*(i%2?-1:1));
            need(abs(m[0])==1);
        }
        ++survive;
        if(partners(a,extra).empty())continue;
        targets.insert(q);
        if(h==1){
            // Verify that exactly one rational prime fails the order-three
            // decomposition test, at exponent equal to its residue degree.
            Z rem=k;
            for(Z p=2;rem>1;++p) {
                if(p*p>rem)p=rem;
                if(rem%p)continue;
                int e=0;
                do{rem/=p;++e;}while(rem%p==0);
                if(p==3)continue;
                Z sq=p%37*(p%37)%37;
                if(sq*sq%37==1) {
                    need(p%37==1&&e==(p%3==1?1:2));
                    exceptional[q].insert(p);
                }
            }
            need(exceptional[q].size()==1);
        }
    }
    cout<<"distinct targets "<<seen.size()<<" positive "<<positive<<" residual "<<survive
        <<" compatible "<<targets.size()<<"\n";
    set<Z> bad;
    map<int,Profile> cases;
    map<int,set<Profile>> lists;
    int i,j,records=0;
    while(cin>>i>>j){
        Profile a{},b{};
        for(int& e:a)cin>>e;
        for(int& e:b)cin>>e;
        int dummy;
        for(int c=0;c<16;++c)cin>>dummy;
        need(bool(cin) && j==int(lists[i].size()));
        need(lists[i].insert(b).second);
        if(!cases.count(i)){
            auto q=canonical(score(expand(a)));
            need(targets.erase(q)==1);
            cases[i]=a;
            for(auto p:exceptional[q])bad.insert(p);
        }
        need(cases[i]==a);
        ++records;
    }
    need(targets.empty() && cases.size()==29 && records==120);
    for(auto const& kv:cases)need(lists[kv.first]==partners(kv.second,extra));
    need(bad==set<Z>{149,3701,14653,291043,16295023,33821257});
    cout<<"verified "<<cases.size()<<" targets, "<<records<<" partners, "<<bad.size()<<" exceptional primes\n";
}
