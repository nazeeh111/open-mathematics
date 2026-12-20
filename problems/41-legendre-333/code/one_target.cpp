// All mixed targets for the non-invariant ideal case. Enumerate
// D in lexicographic order. Treat earlier prefixes as competitors.
#include "sextic.hpp"
#include <unordered_set>
using namespace std;
static unordered_set<U> seen;
static int total,center;
static U tried,kept,positive,possible,returned;
static Vec a;
static void test(){
    ++tried;
    if(!bound(a,12925000))return;
    ++kept;
    Six lags;
    for(int i=0;i<6;i++)lags[i]=dot(a,a,1<<i);
    U h=key(lags);
    if(!seen.insert(h).second)return;
    K t{};
    int s=167-total*total;
    for(int j=5;j>=0;j--){
        t[j]=167-int(h&511);
        s-=6*t[j];
        h>>=9;
    }
    need(!h&&s==167-norm2(a)&&s>=0&&s<=163);
    t[6]=s;
    U n=field(t);
    if(!n)return;
    ++positive;
    vector<U> p;
    if(!factors(n,p,true))return;
    ++possible;
    int u=0,v=0;
    for(U q:p){
        int d=period(q);
        if(d==1)u++;
        if(d==4||((d==1||d==2)&&q%3==1))v++;
    }
    if(u){
        auto f=choices(t,p);
        for(auto& b:f)if(b.p%3==1)b.e*=2;
        if(!eligible(f,int(f.size())-1,0,false))u=0;
    }
    if(!u&&!v)return;
    ++returned;
    cout<<key(lags)<<" "<<u<<" "<<v<<" "<<n;
    for(U b:p)cout<<" "<<b;
    cout<<"\n";
}
static void generate(int j,int sum,int energy){
    if(energy<0||sum*sum>(12-j)*energy||abs(sum)>3*(12-j))return;
    if(j==12){
        for(int i=1;i<12;i++){
            for(int r=0;r<12;r++){
                int b=a[(r+i)%12];
                if(b<a[r])return;
                if(b>a[r])break;
            }
        }
        test();
        return;
    }
    int z=j?max(a[0],sum-3*(11-j)):-3;
    for(;z<=3;z++){
        a[j]=z;
        // Once a new entry equal to the first is reached we can
        // reject a smaller suffix when its first mismatch is known.
        bool ok=true;
        for(int i=1;i<=j&&ok;i++)if(a[i]==a[0]){
            for(int r=i+1;r<=j;r++){
                if(a[r]<a[r-i])ok=false;
                if(a[r]!=a[r-i])break;
            }
        }
        if(ok)generate(j+1,sum-z,energy-z*z);
    }
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    need(argc==2);init();
    int k=atoi(argv[1]);need(k>=0&&k<6);
    const int ct[]={2,-1,2,-1,-1,-1},s[]={2,2,-4,-4,8,-10};
    center=a[12]=ct[k];total=s[k];
    generate(0,(total-center)/3,(167-center*center)/3);
    cout<<"done "<<k<<" "<<tried<<" "<<kept<<" "<<seen.size()<<" "
        <<positive<<" "<<possible<<" "<<returned<<"\n";
}
