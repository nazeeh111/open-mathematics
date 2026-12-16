#include "ortho.hpp"
#include <numeric>
#include <map>
#include <fstream>
#include <set>
#include <unordered_set>
using Z=__int128_t;
using K=array<int,7>;
static int structure[6][6][6],orbit[37],rep[7],ctable[6];
static vector<int> primes;
static void init(){
    prepare();
    vector<bool> composite(5000001);
    for(int i=2;i<=5000000;i++)if(!composite[i]){
        primes.push_back(i);
        for(int j=i+i;j<=5000000;j+=i)composite[j]=true;
    }
    orbit[0]=6;
    for(int i=0,y=1;i<36;i++,y=2*y%37){
        orbit[y]=i%6;ctable[i%6]+=cosine[9*y];
        if(i<6)rep[i]=y;
    }
    for(int i=1;i<37;i++)for(int j=1;j<37;j++){
        int k=(i+j)%37;
        if(!k)for(int t=0;t<6;t++)--structure[orbit[i]][orbit[j]][t];
        else if(rep[orbit[k]]==k)++structure[orbit[i]][orbit[j]][orbit[k]];
    }

}
static U norm(const K& row){
    // Use -1=sum eta_i. At the end all six coefficients must agree.
    Z u[6];
    for(int i=0;i<6;i++)u[i]=row[i]-row[6];
    for(int k=1;k<6;k++){
        Z v[6]={};
        for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            Z a=u[i]*(row[(j+k)%6]-row[6]);
            for(int h=0;h<6;h++)v[h]+=a*structure[i][j][h];
        }
        for(int i=0;i<6;i++)u[i]=v[i];
    }
    for(int i=1;i<6;i++)need(u[i]==u[0]);
    if(u[0]>=0)return 0;
    need(-u[0]<=Z(5000000)*5000000);
    return U(-u[0]);
}

static inline U mul(U a,U b,U p){return (__uint128_t(a)*b)%p;}
static inline U pow0(U a,U e,U p){U u=1;for(;e;e>>=1,a=mul(a,a,p))if(e&1)u=mul(u,a,p);return u;}
// An early exit is allowed only for a proved prime; otherwise continue trial division.
static unordered_set<U> proven;
static bool certify(U x){
   if(x<2)return false;
   if(x%2==0)return x==2;
   if(proven.count(x))return true;
   if(pow0(2,x-1,x)!=1)return false;
   auto test=[x](U p){
       for(U i=2;i<=19&&i<x;i++){
          if(pow0(i,x-1,x)!=1)return false;
          if(gcd(x,pow0(i,(x-1)/p,x)+x-1)==1)return true;
       }
       return false;
   };
   U t=x-1;
   for(U p:primes){
       if(p*p>t)break;
       if(p==101&&t>10000&&certify(t))break;
       if(t%p==0){
          do{t/=p;}while(t%p==0);
          if(!test(p))return false;
       }
   }
   if(t>1&&!test(t))return false;
   proven.insert(x);return true;
}
static set<U> dkeys[4];
static bool extra=false;
struct Factors{int issue;vector<U> ps;};
static map<U,Factors> cache;
static void prime(U p,int a,Factors& z){
  need(p!=37);
  int d=1,r=p%37;
  while(r!=1){r=(r*int(p%37))%37;++d;}
  int f=d/gcd(6,d);need(a%f==0);
  z.ps.insert(z.ps.end(),a,p);
  if(d%2==0&&(a/f)%2)z.issue=-1;
  if(d==1&&z.issue==0)z.issue=1;
}
static const Factors& factors(U n){
  auto it=cache.find(n);
  if(it!=cache.end())return it->second;
  auto& w=cache[n];w.issue=0;
  for(U p:primes){
      if(p*p>n)break;
      if(extra&&p==101&&certify(n))break;
      if(n%p)continue;
      int k=0;
      do{n/=p;++k;}while(n%p==0);
      prime(p,k,w);
      if(w.issue<0)return w;
      if(extra&&p>=101&&n>10000&&certify(n))break;
  }
  if(n>1)prime(n,1,w);
  return w;
}
static int k37(U p){
    U z=1;
    for(U i=2;z==1;i++)z=pow0(i,(p-1)/37,p);
    U v=1,u=1;
    for(int i=1;i<37;i++){
       u=mul(u,z,p);
       v=mul(v,pow0(p+1-u,i*i*i*i%37,p),p);
    }
    U w=pow0(v,(p-1)/37,p);
    U t=1;
    for(int i=0;i<37;++i,t=mul(t,z,p))if(w==t)return i;
    need(false);return -1;
}
static map<U,int> sym;
static int possible(const K& k){
    for(int i=0;i<6;i++){
       int64_t a=k[6]*1000000;
       for(int j=0;j<6;j++)a+=int64_t(ctable[(i+j)%6])*k[j];
       if(a< -7000||a>167007000)return -2;
    }
    U n=norm(k);
    if(!n)return -2;
    auto& w=factors(n);
    if(w.issue<=0)return w.issue;
    U t=0;
    for(U p:w.ps)if(p%37==1){if(t)return 2;t=p;}
    need(t);
    auto it=sym.find(t);
    if(it==sym.end())it=sym.emplace(t,k37(t)).first;
    return it->second==0?1:0;
}
static U hist[5][8], accepted[5][8][8];
static int q,harp;
static Vec r,p,y;
static U dkey,rv,pv;
static K d;
static vector<int> letters[12];
static int leftsum[13],rightsum[13],mine[13];
static U seen[5][8];
static void step(int j,int s,int e){
   if(s<leftsum[j]||s>rightsum[j]||e<mine[j])return;
   if(j==12){
      need(s==0&&mass(y)==1);
      seen[q][harp+2]++;
      int c=6;K k{};
      for(int i=0;i<7;i++){
         int a=dot(y,y,i==c?0:rep[i]);
         int u=(i==c?668:0)-a-18;
         need((u-37)%4==0);
         k[i]=(u-37)/4;
      }
      int v=possible(k);
      ++accepted[q][harp+2][v+2];
      if(v<0||(!v&&!harp))return;
      cout<<"y "<<q<<" "<<rv<<" "<<pv<<" "<<harp<<" "<<v<<" ";
      for(int a:y)cout<<char('0'+(a+9)/2);
      for(int a:d)cout<<" "<<a;
      for(int a:k)cout<<" "<<a;
      cout<<"\n";
      return;
   }
   for(int a:letters[j]){y[j]=a;step(j+1,s-a,e-a*a);}
}
static void read0(){
    r=unpack(rv);p=unpack(pv);
    need(mass(r)==(q<2?-14:q==2?-11:-9));
    need(mass(p)==(q==0?-11:q==1?-5:q==2?-2:-7));
    for(int i=0;i<=6;i++){
        int s=i==6?0:rep[i];
        int m=dot(r,p,s);
        need(m==dot(p,r,s));
        int w=dot(p,p,s)+dot(r,r,s)-m;
        d[i]=(i==6?167:0)-w;
    }
    int u=q==0?2:q==1?-4:q==2?8:-10;
    need(d[6]+6*accumulate(d.begin(),d.begin()+6,0)==u*u);
    harp=possible(d);
    hist[q][harp+2]++;
    if(harp<0)return;
    Six z;copy_n(d.begin(),6,z.begin());
    need(dkey==key(z)&&pack(r)==rv&&pack(p)==pv);
    if(extra&&harp==0&&!dkeys[q].count(dkey))return;
    for(int i=11;i>=0;i--){
        letters[i].clear();int h=999;
        for(int k=-3;k<=3;k+=2){
          if(abs(k+2*r[i])>3||abs(k+2*p[i])>3)continue;
          int x=3*k+2*(r[i]+p[i]);
          letters[i].push_back(x);
          h=min(h,x*x);
        }
        need(h<999);
        leftsum[i]=leftsum[i+1]+letters[i][0];rightsum[i]=rightsum[i+1]+letters[i].back();
        mine[i]=mine[i+1]+h;
    }
    int hi=q==0?-1:q==1?1:q==2?(r[12]==1?-3:3):-1;
    y[12]=3*hi+2*(r[12]+p[12]);
    need((1-y[12])%3==0&&abs(y[12])<=9);
    step(0,(1-y[12])/3,(613-y[12]*y[12])/3);
}
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);init();
  need(argc==3);int mode=atoi(argv[1]);extra=mode==1;
  ifstream keys(argv[2]);int t;U k;
  while(keys>>t>>k)dkeys[t].insert(k);
  need(dkeys[0].size()+dkeys[1].size()+dkeys[2].size()+dkeys[3].size()>0);
  int n;need(bool(cin>>n)&&n>0);
  for(int h=0;h<n;h++){
     int a;need(bool(cin>>a>>rv>>pv>>dkey));q=mode?(a==2?3:2):int(a!=0);
     read0();

  }
  for(int i=0;i<4;i++)for(int j=0;j<5;j++)if(hist[i][j]){
     cout<<"end "<<i<<" "<<j-2<<" "<<hist[i][j]<<" "<<seen[i][j];
     for(int k=0;k<5;k++)cout<<" "<<accepted[i][j][k];cout<<endl;
  }

}
