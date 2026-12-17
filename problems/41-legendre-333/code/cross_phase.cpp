// Actual cyclic correlations on a reflected word with a known projection.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using Mask=array<U,6>;
using Dbl=array<U,12>;
using A=array<int,111>;
using X=array<int,9>;
using T=array<int,3>;
static void need(bool x){if(!x){cerr<<"inconsistent lift input\n";exit(2);}}
static int mod(int i){return (i%3+3)%3;}
static int crt(int r,int j){return (37*r+297*j)%333;}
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
// Two bit planes for vectors over F_3 of length at most 32.
static inline U neg(U a){return (a<<32)|(a>>32);}
static inline U add(U a,U b){U t=a^b;return (t&~neg(t))|neg(a&b);}
static inline U sx(int i,int x){return x?U(1)<<(i+32*(x-1)):0;}
static inline int get(U a,int i){return (a>>i&1)+2*(a>>(i+32)&1);}
static inline U sub(U a,U b){return add(a,neg(b));}

struct Pair {U h=0,k=0;};
static Pair neg(Pair a){return {neg(a.h),neg(a.k)};}
static Pair add(Pair a,Pair b){return {add(a.h,b.h),add(a.k,b.k)};}
struct Linear {
    Pair v[36]{};
    U label[36]{};
    U offset=0;
    U ker[32]{};
    int dim=0;
    bool reduce(Pair& x,U& u){
        while(x.h||x.k){
            U f=x.h?x.h:x.k;
            int a=__builtin_ctzll(f|neg(f));
            int i=a+(x.h?0:18);
            bool plus=get(f,a)==1;
            if(!label[i]){
                v[i]=plus?x:neg(x);label[i]=plus?u:neg(u);
                return false;
            }
            x=add(x,plus?neg(v[i]):v[i]);
            u=add(u,plus?neg(label[i]):label[i]);
        }
        return true;
    }
    template<class F> bool init(int n,F fn){
        auto b=fn(0);
        for(int i=0;i<n;i++){
            U s=U(1)<<i;
            Pair x=add(fn(s),neg(b));
            if(reduce(x,s))ker[dim++]=s;
        }
        return reduce(b,offset);
    }
    template<class F> void loop(int i,U x,F& fn){
        if(i==dim){fn(x);return;}
        loop(i+1,x,fn);
        loop(i+1,add(x,ker[i]),fn);
        loop(i+1,sub(x,ker[i]),fn);
    }
};
struct Data {
    A row;
    int n=0,j[12][3]{},f=0,idx=0,g=0;
    Mask fixed{},masks[37][3]{};
    U stats[8]{};
    void prepare(const string& s){
        need(s.size()==39);
        for(int i=0;i<111;i++)row[i]=2*(s[3*cls[i%37]+i%3]-'0')-3;
        for(int i=0;i<37;i++){
            int x=row[crt(0,i)%111],p=row[crt(1,i)%111];
            need(p==row[crt(2,i)%111]);
            int a=x==3||x==-1?1:-1;
            if(a<0)set1(fixed,crt(0,i));
            if(x-a<0)for(int r:{3,6})set1(fixed,crt(r,i));
            for(int k=0;k<3;k++)for(int r:{1+3*k,8-3*k}){
                if(p==-3)set1(fixed,crt(r,i));
                if(abs(p)==1)for(int q=0;q<3;q++)if((q==k)==(p==1))set1(masks[i][q],crt(r,i));
            }
        }
        need(abs(row[37])==3);
        for(int i=0;i<12;i++){
            int w=rep[i];
            if(abs(row[crt(1,w)%111])==1){
                for(int l=0;l<3;l++,w=w*10%37)j[n][l]=w;
                ++n;
            }
        }
        need(8<=n&&n<=11);f=10+111*g;
    }
    Mask word(U d,U b)const{
        Mask x=fixed;
        for(int i=0;i<n;i++){
            int v=i?get(b,i-1):0;
            joinMask(x,masks[j[i][0]][v]);
            for(int l=1;l<3;l++)joinMask(x,masks[j[i][l]][(v+get(d,2*i+l-1))%3]);
        }
        return x;
    }
    Pair linear(U d)const{
        auto x=doubled(word(d,0));
        auto L=[&](int a){return countat(x,(a+111)%333)-countat(x,a);};
        Pair v;
        for(int i=1;i<=18;i++){
            int a=crt(1,i);
            v.h|=sx(i-1,mod(L(a*f%333)-L(a)));
        }
        return v;
    }
    Pair square(U d,U b)const{
        auto x=doubled(word(d,b));
        Pair v;
        for(int i=1;i<=18;i++){
            int a=crt(1,i);
            v.h|=sx(i-1,mod(countat(x,a*f%333)-countat(x,a)));
            a=crt(0,i);
            v.k|=sx(i-1,mod(countat(x,a*f%333)-countat(x,a)));
        }
        return v;
    }
    void final(U d,U b){
        stats[3]++;
        auto w=word(d,b);auto x=doubled(w);
        for(int i=1;i<=166;i++)if(countat(x,i)!=countat(x,(i*f)%333))return;
        stats[4]++;
        X t{};A q{};
        for(int i=0;i<333;i++){
            need(get1(w,i)==get1(w,260*i%333));
            t[i%9]+=1-2*get1(w,i);q[i%111]+=1-2*get1(w,i);
        }
        need(q==row);
        if(inner_product(t.begin(),t.end(),t.begin(),0)>585)return;
        stats[5]++;
        cout<<"hit "<<idx<<" "<<g<<" ";for(int i=0;i<333;i++)cout<<(get1(w,i)?'-':'+');cout<<endl;
    }
    void solve(){
        Linear l;
        auto fn=[&](U d){return linear(d);};
        need(l.init(2*n,fn));need(l.dim==2*n-12);
        U fixedAction=0;
        for(int i=0;i<n;i++)fixedAction|=sx(2*i,g)|sx(2*i+1,2*g%3);
        auto next=[&](U d){
            ++stats[0];
            if(d==fixedAction)return;
            ++stats[1];
            Linear q;
            auto h=[&](U b){return square(d,b);};
            if(!q.init(n-1,h))return;
            ++stats[2];
            auto run=[&](U b){final(d,b);};
            q.loop(0,q.offset,run);
        };
        l.loop(0,l.offset,next);
        cout<<"done "<<idx<<" "<<g<<" "<<n<<" "<<l.dim;
        for(int i=0;i<=5;i++)cout<<" "<<stats[i];
        cout<<endl;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();int j=0;string x,y;
    while(cin>>x>>y){
        for(int g=0;g<=2;g++){
            Data d;d.idx=j;d.g=g;d.prepare(y);d.solve();
        }
        ++j;
    }
    need(j==22&&cin.eof());
}
