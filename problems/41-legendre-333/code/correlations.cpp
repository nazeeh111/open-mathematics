#include "sextic.hpp"
// Both length-37 words may have trivial multiplier group. Enumerate
// the possible correlations if one is invariant under H3.
static K x;
static U ncounts[12];
static bool viable(const K& k,vector<U>& ps,U* c){
    ++c[0];
    U n=field(k);
    if(!n)return false;
    ++c[1];
    if(!factors(n,ps,false))return false;
    ++c[2];
    U last=0;int amt=0;
    for(U p:ps)if(p%37==1)amt++,last=p;
    if(!amt||(amt==1&&k37(last)))return false;
    ++c[3];
    auto l=choices(k,ps);
    if(!eligible(l,int(l.size())-1,0,false))return false;
    ++c[4];
    return true;
}
static void test(int period){
    ++ncounts[0];ncounts[1]+=period;
    K y{};
    for(int i=0;i<6;i++){
       int q=1000000*x[6];
       for(int j=0;j<6;j++)q+=x[j]*ctable[(j+i)%6];
       if(q< -1600||q>167001600)return;
       y[i]=-5-x[i];
    }
    y[6]=162-x[6];
    vector<U> a,b;
    if(!viable(x,a,ncounts+2)||!viable(y,b,ncounts+7))return;
    for(int j=0;j<7;j++)cout<<(j?" ":"")<<x[j];
    for(auto& t:{a,b}){
        cout<<" "<<t.size();
        for(auto v:t)cout<<' '<<v;
    }
    cout<<"\n";
}
static void next(int i,int p,int s,int n){
    if(s*s>(6-i)*n||n<0)return;
    if(i==6){if(6%p==0)test(p);return;}
    int first=i?x[i-p]:-45;
    for(int v=max(first,s-45*(5-i));v<=min(s+45*(5-i),45);v++){
        if(v*v>n)continue;
        int w=s-v;
        if(w*w>(5-i)*(n-v*v))continue;
        x[i]=v;
        next(i+1,v==first?p:i+1,w,n-v*v);
    }
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    need(argc==2);
    int k=atoi(argv[1]);need(0<=k&&k<=12);
    x[6]=9+6*k;
    int e=(6*167*(57+37*k)+81-37*x[6]*x[6])/222;
    need(e>=0&&e<46*46);
    next(0,1,-3-k,e);
    cout<<"done "<<k;
    for(auto u:ncounts)cout<<' '<<u;
    cout<<endl;
}
