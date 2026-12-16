// No multiplier assumed on the length-37 words. Enumerate powers
// with H3 symmetry from multisets. Check the norms via rational CRT.
#include "audit_arith.hpp"
#include <sstream>
#include <string>
using namespace audit;
using namespace std;
using I=int64_t;
using Vec=array<int,7>;
static Vec x;
static constexpr I pr[2]={14800001,14800223},roots[2]={6929419,8960772};
static I tab[2][6],c[6],inv;
static int ind[37];
static U cnt[12];
static vector<string> hits;
static void prepare(){
    int n,b[333];require(bool(cin>>n)&&n==25846028);
    for(int& j:b)require(bool(cin>>j));
    for(int i=0,j=1;i<36;i++,j=2*j%37){
        ind[j]=i%6;
        c[ind[j]]+=b[9*j];
    }
    for(int h=0;h<2;h++){
        for(int j=2;I(j)*j<=pr[h];j++)require(pr[h]%j);
        I z=1;
        for(int j=1;j<=36;j++){
            z=z*roots[h]%pr[h];
            require(z!=1);
            tab[h][ind[j]]+=z;
        }
        require(z*roots[h]%pr[h]==1);
    }
    inv=power(Large(pr[1]),pr[0],pr[1]-2);
    require(inv*pr[0]%pr[1]==1);
}
static I field(const Vec& t){
    I a[2]={1,1};
    for(int h=0;h<2;h++)for(int j=0;j<6;j++){
        I u=t[6];
        for(int k=0;k<6;k++)u+=t[(j+k)%6]*tab[h][k];
        a[h]=((u%pr[h]+pr[h])*a[h])%pr[h];
    }
    I n=a[0]+pr[0]*(((pr[1]+a[1]-a[0])*inv)%pr[1]);
    if(n>pr[0]*pr[1]/2)n-=pr[0]*pr[1];
    require(abs(n)<25000000000000LL);
    return n;
}
static bool eligible(const Factors& ps,const Vec& t){
    array<U,37> counts{};counts[0]=1;U fixed=1;
    for(auto [p,a]:ps)if(p%37==1){
        auto [u,k]=character(p);
        W x=raised(p,a,u),q=1;
        for(int j=0;j<a;j++)q*=p;
        Large m(q);int total=0;
        for(int i=0;i<6;i++){
            int h=1<<i;
            W u0=power(m,x,h),z=m.one,r=m.of(t[6]);
            for(int j=1;j<=36;j++){
                z=m.mul(z,u0);
                r=m.add(r,m.mul(z,m.of(32*q+t[ind[j]])));
            }
            int v=0;
            while(v<a&&r%p==0)r/=p,++v;
            if(!v)continue;
            total+=v;fixed*=v+1;
            for(int g:{h,h*10,h*26}){
                int t=k;
                for(int j=0;j<31;j++)t=t*(g%37)%37;
                auto old=counts;counts.fill(0);
                for(int j=0;j<37;j++)
                    for(int b=0;b<=v;b++)counts[(j+b*t)%37]+=old[j];
            }
        }
        require(total==a);
    }
    require(counts[0]>=fixed);
    return counts[0]>fixed;
}
static bool test(const Vec& a,U* b,ostringstream& out){
    (*b)++;
    I n=field(a);if(n<=0)return false;
    ++b[1];auto ps=factor(n);
    int split=0,num=0;W last=0;
    for(auto [p,e]:ps){
        int d=order(p),f=d/gcd(6,d);
        require(e%f==0);
        if(d%2==0&&e/f%2)return false;
        if(d==1)split+=e,last=p;
        num+=e;
    }
    ++b[2];
    if(!split||(split==1&&character(last).second))return false;
    ++b[3];
    if(!eligible(ps,a))return false;
    ++b[4];
    out<<" "<<num;
    for(auto [p,e]:ps)while(e--)out<<" "<<U(p);
    return true;
}
static void inspect(){
    int k=6;
    for(int i=1;i<6;i++){
        if(x[i]!=x[0])continue;
        int j=1;while(j<6&&x[j]==x[(j+i)%6])j++;
        if(j==6){k=i;break;}
        if(x[j]>x[(j+i)%6])return;
    }
    ++cnt[0];cnt[1]+=k;
    Vec y;
    for(int j=0;j<6;j++){
        I u=x[6]*1000000;
        for(int i=0;i<6;i++)u+=c[i]*x[(i+j)%6];
        if(u< -1600||u>167001600)return;
        y[j]=-5-x[j];
    }
    y[6]=162-x[6];
    ostringstream r;
    if(!test(x,cnt+2,r)||!test(y,cnt+7,r))return;
    ostringstream line;
    for(int j=0;j<6;j++)line<<x[j]<<" ";
    line<<x[6]<<r.str();
    hits.push_back(line.str());
}
static void fill0(int i,int s,int n,int low){
    if(n<0||s*s>(6-i)*n||s<(6-i)*low)return;
    if(i==5){
        x[i]=s;
        do{inspect();}while(next_permutation(x.begin()+1,x.begin()+6));
        return;
    }
    for(int j=low;(6-i)*j<=s;j++){
        x[i]=j;
        fill0(i+1,s-j,n-j*j,j);
    }
}
int main(int argc,char**argv){
    require(argc==2);
    int k=atoi(argv[1]);require(0<=k&&k<=12);
    x[6]=9+6*k;prepare();
    fill0(0,-3-k,244+149*k-6*k*k,-35);
    sort(hits.begin(),hits.end());
    for(auto s:hits)cout<<s<<"\n";
    cout<<"done "<<k;for(auto v:cnt)cout<<" "<<v;cout<<endl;
}
