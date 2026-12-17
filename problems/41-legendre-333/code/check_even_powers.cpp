// Real coordinates even in j. Independent generation by partitions,
// with a rational CRT norm check before the local tests.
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

static int power3,count3;
static bool test(const Vec& a,ostringstream& out,bool& live){
    I n=field(a);if(n<=0)return false;
    require(n%3);
    auto ps=factor(n);
    live=false;
    int k=0;
    for(auto [p,e]:ps){
        if(p==37)continue;
        int d=order(p),f=d/gcd(d,6);
        require(e%f==0);
        // Inert over the real 37-field iff the residue degree in that
        // field is odd and p has nontrivial order modulo 3.
        if(p%3==2&&(d/gcd(2,d))%2&&e/f%2)return false;
        if(d%3&&!(p%3==2&&d/gcd(2,d)%2))live=true;
        k+=e;
    }
    out<<" "<<n<<" "<<k;
    for(auto [p,e]:ps)if(p!=37)while(e--)out<<" "<<U(p);
    return true;
}
static void inspect(){
    int orbit=6;
    for(int i=1;i<6;i++){
        int j=0;
        while(j<6 && x[j]==x[(j+i)%6])++j;
        if(j==6){orbit=i;break;}
        if(x[(j+i)%6]<x[j])return;
    }
    ++cnt[1];cnt[0]+=orbit;
    Vec t,u;
    for(int i=0;i<6;i++)u[i]=-(t[i]=x[i]*3);
    t[6]=1+3*count3;u[6]=167-t[6];
    for(int j=0;j<6;j++){
        I h=t[6]*1000000;
        for(int i=0;i<6;i++)h+=c[i]*t[(i+j)%6];
        if(h < -6100||h>167006100)return;
    }
    ++cnt[2];
    ostringstream r;bool a,b;
    if(!test(t,r,a))return;
    ++cnt[3];
    if(!test(u,r,b))return;
    ++cnt[4];++cnt[5+int(a)+2*int(b)];
    if(!a||!b)return;
    ostringstream v;
    v<<power3<<" "<<count3;
    for(int i=0;i<6;i++)v<<" "<<t[i];
    hits.push_back(v.str()+r.str());
}
static void run(int h,int k,int budget,int lo){
    int n=6-h;
    if(budget<0||k*k>budget*n||k<n*lo)return;
    if(n==1){
        x[h]=k;
        do{inspect();}while(next_permutation(x.begin()+1,x.begin()+6));
        return;
    }
    for(int j=lo;n*j<=k&&j<=11;j++){
        x[h]=j;
        run(h+1,k-j,budget-j*j,j);
    }
}
int main(int argc,char**argv){
    require(argc==2);power3=atoi(argv[1]);prepare();
    for(int k=-27;k<=27;k++){
        int t=power3-18*k;
        if(t<1||t>166||(t-1)%3)continue;
        count3=(t-1)/3;
        int b=0;
        while(37*(t*t+54*b)-power3*power3<=167*(37*t-power3))++b;
        require(b<=144);
        run(0,k,b-1,-11);
    }
    for(auto s:hits)cout<<s<<"\n";
    cout<<"done "<<power3;for(U x:cnt)cout<<" "<<x;
    cout<<endl;
}
