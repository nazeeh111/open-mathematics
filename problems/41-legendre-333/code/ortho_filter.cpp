#include "ortho.hpp"
#include <numeric>
#include <map>
#include <fstream>
#include <sstream>
#include <unordered_map>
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
      if(n%p)continue;
      int k=0;
      do{n/=p;++k;}while(n%p==0);
      prime(p,k,w);
      if(w.issue<0)return w;
  }
  if(n>1)prime(n,1,w);
  return w;
}
static inline U mul(U a,U b,U p){return (__uint128_t(a)*b)%p;}
static inline U pow0(U a,U e,U p){U u=1;for(;e;e>>=1,a=mul(a,a,p))if(e&1)u=mul(u,a,p);return u;}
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

static U powroot(U p,int a){
    U x=1;
    for(U j=2;x==1;j++)x=pow0(j,(p-1)/37,p);
    U y=p;for(int i=1;i<a;i++){y*=p;x=pow0(x,p,y);}
    need(pow0(x,37,y)==1&&x%p!=1);return x;
}
struct Place {U p; int pos,e,c;};
using Places=vector<Place>;
static Places choices(const K& k){
    U n=norm(k);need(n);
    auto f=factors(n);need(f.issue==1);
    map<U,int> es;
    for(U p:f.ps)if(p%37==1)es[p]++;
    Places v;
    for(auto [p,a]:es){
        U z=powroot(p,a),y=1;for(int j=0;j<a;j++)y*=p;
        if(!sym.count(p))sym[p]=k37(p);
        int seen=0;
        for(int i=0;i<6;i++){
            int h=1<<i;
            U t=pow0(z,h,y),m=0;
            for(int l=36;l>=0;l--)m=(mul(t,m,y)+y+k[orbit[l]])%y;
            int e=0;
            while(e<a&&m%p==0){e++;m/=p;}
            seen+=e;
            if(e)v.push_back({p,h,e,int(sym[p]*pow0(h,31,37)%37)});
        }
        need(seen==a);
    }
    return v;
}
struct Term{U p;int h,a,b,c;};
using Position=vector<Term>;
static void eligible(const Places& v,int j,int sum,Position& list,vector<Position>& out){
    if(j<0){
       if(!list.empty()&&sum%37==0)out.push_back(list);
       return;
    }
    auto [p,u,k,l]=v[j];
    eligible(v,j-1,sum,list,out);
    for(int a=0;a<=k;a++)for(int b=0;b<=k;b++)for(int c=0;c<=k;c++){
        if((a&&b&&c)||(!a&&!b&&!c))continue;
        list.push_back({p,u,b-a,c-b,a-c});
        eligible(v,j-1,sum+(a+10*b+26*c)*l,list,out);
        list.pop_back();
    }
}
static map<K,vector<Position>> db;
static const vector<Position> none;
static const vector<Position>& allowed(const K& k,int f){
    if(!f)return none;
    auto it=db.find(k);
    if(it!=db.end())return it->second;
    auto& w=db[k];Position z;
    auto v=choices(k);
    eligible(v,int(v.size())-1,0,z,w);
    return w;
}
static vector<U> idx;
static set<U> primesneeded;
static int mapped(const string& s){
    U k=~U(0);
    for(int j=0;j<12;j++){
       U w=s[12]-'0';
       for(int i=0;i<12;i++)w=(w<<4)+(s[(i+j)%12]-'0');
       k=min(k,w);
    }
    auto t=lower_bound(idx.begin(),idx.end(),k<<4);
    return t!=idx.end()&&(*t>>4)==k ? *t&15:0;
}
static set<U> dkeys[4];
static U matched[4][4][4],complete[4][4][4];
static int shape(const K& d,int q){
    Six z;for(int j=0;j<6;j++)z[j]=d[j];
    return int(dkeys[q].count(key(z)));
}
static void print(const vector<Position>& v){
  cout<<" "<<v.size();
  for(auto& z:v){
    cout<<" "<<z.size();
    for(auto [p,h,a,b,c]:z){
       cout<<" "<<p<<" "<<h<<" "<<a<<" "<<b<<" "<<c;
       primesneeded.insert(p);
    }
  }
}
static bool retained(const vector<Position>& a,const vector<Position>& b,bool d0,bool x0){
    return (!a.empty()&&(!b.empty()||x0))||(!b.empty()&&d0);
}
static U nrecords=0,nexamined=0;
static void perform(const string& s){
   if(s.empty()||s[0]!='y')return;
   stringstream in(s);
   string f,y;int q,o,t;U r,p;
   K d{},x{};
   in>>f>>q>>r>>p>>o>>t>>y;
   need(bool(in)&&f=="y"&&o>=0&&t>=0&&o+t>0&&q>=0&&q<4&&y.size()==13);
   for(int& a:d)need(bool(in>>a));
   for(int& a:x)need(bool(in>>a));
   int d0=shape(d,q),x0=(mapped(y)&(q==0?3:q==2?8:4))!=0;
   ++nrecords;
   matched[q][d0+2*(o>0)][x0+2*(t>0)]++;
   if(!(o||d0)||!(t||x0))return;
   auto& a=allowed(d,o);
   if(a.empty()&&(!d0||!t))return;
   auto& b=allowed(x,t);
   if(!retained(a,b,d0,x0))return;
   complete[q][d0+2*(!a.empty())][x0+2*(!b.empty())]++;
   ++nexamined;
   cout<<s<<" "<<d0<<" "<<x0;
   print(a);print(b);cout<<"\n";
}
int main(int argc,char**argv){
  need(argc>=4);
  ios::sync_with_stdio(false);cin.tie(nullptr);
  init();
  ifstream f(argv[1],ios::binary);
  U w;
  while(f.read(reinterpret_cast<char*>(&w),sizeof(U)))idx.push_back(w);
  need(!idx.empty()&&is_sorted(idx.begin(),idx.end()));
  ifstream file(argv[2]);int q;
  while(file>>q>>w)dkeys[q].insert(w);
  for(int j=0;j<4;j++)cerr<<j<<" "<<dkeys[j].size()<<endl;
  for(int i=3;i<argc;i++){
      ifstream part(argv[i]);need(bool(part));string s;
      while(getline(part,s))perform(s);
  }
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)if(matched[i][j][k]||complete[i][j][k])
     cerr<<"table "<<i<<" "<<j<<" "<<k<<" "<<matched[i][j][k]<<" "<<complete[i][j][k]<<endl;
  cout<<"done "<<nrecords<<" "<<nexamined<<" "<<primesneeded.size()<<endl;
}
