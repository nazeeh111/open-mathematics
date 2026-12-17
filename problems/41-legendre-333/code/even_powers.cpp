// The additional inert primes here have odd order modulo 37.
// Do not include the ramified prime 37 in the unramified tests.
#include "sextic.hpp"
static bool local(const K& v,U& n,vector<U>& ps){
    n=field(v);if(!n)return false;
    need(n%3!=0);
    U z=n;while(z%37==0)z/=37;
    if(!factors(z,ps,true))return false;
    for(size_t i=0;i<ps.size();){
        U prime=ps[i];int k=0;
        while(i<ps.size()&&ps[i]==prime)i++,k++;
        int d=period(prime);
        if(prime%3==2 && d%2==1 && (k/(d/gcd(6,d)))%2)return false;
    }
    return true;
}
static bool free19(U p){
    int d=period(p);
    return d==4||((d==1||d==2)&&p%3==1);
}
static U stats[12];static int V,m;static K t,u;
static bool live(const vector<U>& v){
   for(auto p:v)if(free19(p))return true;
   return false;
}
static void take(){
    ++stats[0];
    for(int k=1;k<6;k++)for(int i=0;i<6;i++){
        int x=t[(i+k)%6];if(x<t[i])return;if(x>t[i])break;
    }
    ++stats[1];
    for(int i=0;i<6;i++){
        int64_t q=int64_t(1000000)*t[6];
        for(int j=0;j<6;j++)q+=int64_t(t[j])*ctable[(j+i)%6];
        if(q< -6100||q>167006100)return;
    }
    ++stats[2];
    U a,b;
    vector<U> x,y;
    for(int i=0;i<=6;i++)u[i]=167*int(i==6)-t[i];
    if(!local(t,a,x))return;
    ++stats[3];
    if(!local(u,b,y))return;
    ++stats[4];
    int l=live(x)+2*live(y);
    ++stats[5+l];
    if(l!=3)return;
    cout<<V<<" "<<m;
    for(int i=0;i<6;i++)cout<<" "<<t[i];
    cout<<" "<<a<<" "<<x.size();
    for(U p:x)cout<<" "<<p;
    cout<<" "<<b<<" "<<y.size();
    for(U p:y)cout<<" "<<p;
    cout<<"\n";
}
static void visit(int i,int s,int b){
    if(b<0||s*s>(6-i)*b)return;
    if(i==6){need(s==0);take();return;}
    for(int a=-11;a<=11;a++){
        if(i==5&&a!=s)continue;
        t[i]=a*3;
        visit(i+1,s-a,b-a*a);
    }
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();need(argc==2);V=atoi(argv[1]);
 for(m=0;m<=55;m++){
   int e=t[6]=1+3*m;
   if((V-e)%18)continue;
   int b=167*(37*e-V)-37*e*e+V*V;
   need(b<37*54*144);
   if(b<0)continue;
   visit(0,(V-e)/18,b/(37*54));
 }
 cout<<"done "<<V;for(auto v:stats)cout<<" "<<v;cout<<endl;
}
