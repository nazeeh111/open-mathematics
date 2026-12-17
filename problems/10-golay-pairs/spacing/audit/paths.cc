// Independent support closure audit. Input format is the pair of base-5
// coefficient strings, low to high, produced by words.cc.
// Build: c++ -O3 -std=c++17 paths.cc -o paths
// Run: ./paths < directions.txt
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Edge=pair<Mask,Mask>;
using Rows=pair<vector<int>,vector<int>>;
#include "range.h"
int mod5(int n){n%=5;return n<0?n+5:n;}
bool ternary(int t){return t==0||t==1||t==4;}
int width(Mask x){return x?32-__builtin_clz(x):0;}
Mask ones(int w){assert(w>=0&&w<=CAP);return (Mask(1)<<w)-1;}
Mask reflect(Mask x,int w){
  assert(w>0&&w<=CAP&&x<=ones(w));
#if defined(__clang__)
  return __builtin_bitreverse32(x)>>(32-w);
#else
  Mask r=0;for(int i=0;i<w;i++){r=(r<<1)|(x&1u);x>>=1;}return r;
#endif
}
struct Half {
  // Coefficients after multiplication by a prefix of T, including its tail.
  array<unsigned char,CAP> p{},q{};
  Mask x=0,y=0,rx=0,ry=0;
};
struct Catalog {
  string P,Q;
  int f,W,minimum;
  int rejected=0,minwt=99;
  long long attempts=0,completed=0;
  vector<Edge> edges;
  vector<Mask> fixed;
  uint64_t signature=14695981039346656037ULL;
  Catalog(string P_,string Q_,int maxw,int low):P(P_),Q(Q_),f(int(P.size())-1),W(maxw),minimum(low){
    assert(W<=CAP&&f>=1&&Q.size()==P.size()&&P[0]=='1'&&Q[0]=='1');
    assert((p(f)==2||p(f)==3)&&p(f)+q(f)==5);
    for(int i=0;i<=f;i++)assert(q(i)==mod5(q(f)*p(f-i)));
    generate();if(!rejected)index();
  }
  int p(int i)const{return P[i]-'0';}
  int q(int i)const{return Q[i]-'0';}
  void extend(const vector<Half>& prev,vector<Half>& next,int j){
    for(const auto& l:prev)for(int c=0;c<5;c++){
      if(j==0&&c!=1)continue;
      int a=(l.p[j]+c)%5,b=(l.q[j]+c)%5;
      if(!ternary(a)||!ternary(b))continue;
      Half r=l;
      for(int k=0;k<=f;k++){
        r.p[j+k]=(l.p[j+k]+c*p(k))%5;
        r.q[j+k]=(l.q[j+k]+c*q(k))%5;
      }
      r.x|=Mask(a!=0)<<j;r.y|=Mask(b!=0)<<j;
      r.rx=(l.rx<<1)|(a!=0);r.ry=(l.ry<<1)|(b!=0);
      next.push_back(r);
    }
  }
  // If T has m=a+b terms, write it as the first a terms plus the
  // reflected last b terms, normalized separately. The right end of
  // (P*T,Q*T) is +/- the reflection of (Q*S,-P*S), S_0=1.
  // The two halves overlap on just f sites. All other sites passed extend().
  bool join(const Half& l,const Half& r,int a,int b,int sign) {
    ++attempts;
    Mask x=l.x|(r.ry<<(a+f)),y=l.y|(r.rx<<(a+f));
    for(int i=0;i<f;i++){
      int k=b+f-1-i;
      int u=(5+l.p[a+i]+sign*r.q[k])%5;
      int v=(5+l.q[a+i]-sign*r.p[k])%5;
      if(!ternary(u)||!ternary(v))return true;
      x|=Mask(u!=0)<<(a+i);y|=Mask(v!=0)<<(a+i);
    }
    ++completed;int wt=__builtin_popcount(x)+__builtin_popcount(y);assert(wt%5==0);
    minwt=min(minwt,wt);
    if(wt<minimum){rejected=wt;return false;}
    edges.emplace_back(x,y);
    return true;
  }
  void generate(){
    if(f==1&&minimum>10){rejected=10;return;}
    vector<vector<Half>> levels(1);levels[0].push_back(Half{});
    for(int m=2;m+f<=W;++m){
      int a=(m+1)/2,b=m/2;
      if(int(levels.size())<=a){levels.emplace_back();extend(levels[a-1],levels[a],a-1);}
      for(auto& l:levels[a])for(auto& r:levels[b]){
        if(!join(l,r,a,b,1)||!join(l,r,a,b,-1))return;
      }
    }
  }
  void index(){
    sort(edges.begin(),edges.end());edges.erase(unique(edges.begin(),edges.end()),edges.end());
    for(auto e:edges){
      auto [x,y]=e;int w=width(x);assert((x&1)&&(y&1)&&w==width(y)&&w<=W&&w>=f+2);
      Edge back{reflect(y,w),reflect(x,w)};
      assert(binary_search(edges.begin(),edges.end(),back));
      if(back==e)fixed.push_back(x);
      for(Mask t:{x,y}){signature^=t;signature*=1099511628211ULL;}
    }
  }
  bool has(Mask x,Mask y) const {
    if(!x)return !y;
    int t=__builtin_ctz(x);
    return !(y&ones(t))&&binary_search(edges.begin(),edges.end(),Edge{x>>t,y>>t});
  }
  // Independent direct quotient check at short widths. Solve for the next
  // v coefficient from Q*u=P*v and test the entire remaining product tail.
  void forward_check(int limit) const {
    assert(!rejected&&limit<=W);
    set<Edge> truth;
    int u[CAP]={1},v[CAP]={1};
    auto recurse=[&](auto&& self,int i,Mask x,Mask y)->void{
      if(u[i]&&v[i]){
        bool ok=true;
        for(int k=i+1;k<=i+f;k++){
          int sum=0;
          for(int j=k-i;j<=min(f,k);j++)sum+=q(j)*u[k-j]-p(j)*v[k-j];
          if(sum%5){ok=false;break;}
        }
        if(ok)truth.emplace(x,y);
      }
      if(i+1==limit)return;
      int c=0;
      for(int j=1;j<=min(f,i+1);j++)c+=q(j)*u[i+1-j]-p(j)*v[i+1-j];
      for(int next:{0,1,4}){
        u[i+1]=next;v[i+1]=mod5(next+c);
        if(ternary(v[i+1]))self(self,i+1,x|(Mask(next!=0)<<(i+1)),y|(Mask(v[i+1]!=0)<<(i+1)));
      }
    };
    recurse(recurse,0,1,1);
    set<Edge> listed;
    for(auto e:edges)if(width(e.first)<=limit)listed.insert(e);
    assert(listed==truth);
  }
};
// Solve via two reflections of the C mask. The first swaps C and its
// complement over all n sites. The second identifies D with reversed C
// over L=n-s sites. Each reflection is an involution of the residues.
// On gcd=1 the graph is a chain, solved from a fixed endpoint of the
// second reflection. On gcd=2 it is a cycle, started at class zero.
struct Solver {
  const Catalog& c;
  int n,h,s,g;
  int N[21],L[21],need[21],R[21],M[21];
  long long visits=0;
  Solver(const Catalog& cat,int n_,int h_,int s_):c(cat),n(n_),h(h_),s(s_),g(gcd(h,s)){
    assert(g<=2&&h<=20&&s>=1&&s<=n/2&&h<=n-s);
    for(int j=0;j<h;j++){
      N[j]=(n+h-1-j)/h;L[j]=(n-s+h-1-j)/h;need[j]=(s+h-1-j)/h;
      R[j]=(n-1-j)%h;M[j]=(n-s-1-j)%h;
      assert(N[j]<=CAP&&L[j]<=c.W);
    }
    for(int j=0;j<h;j++){
      assert(N[j]==N[R[j]]&&N[j]-L[R[j]]==need[j]&&L[j]==L[M[j]]);
      assert(R[M[j]]==(j+s)%h&&M[R[j]]==(j+h-s%h)%h);
    }
  }
  bool fits(int j,Mask x)const{return x<=ones(L[j])&&(x&ones(need[j]))==ones(need[j]);}
  bool walk(int j,Mask x,int seen,Mask anchor){
    ++visits;
    assert(seen<=h&&fits(j,x));
    int k=R[j];Mask y=ones(N[j])^reflect(x,N[j]);
    if(k==j){assert(g==1&&seen==h);return x==y;}
    if(g==2&&k==0){assert(seen==h);return y==anchor;}
    if(!fits(k,y))return false;
    int a=M[k];
    auto next=[&](Mask z)->bool{
      if(k==a){assert(g==1&&seen+1==h);return y==z;}
      if(!fits(a,z))return false;
      return walk(a,z,seen+2,anchor);
    };
    if(!y)return next(0);
    int t=__builtin_ctz(y);
    Mask normalized=y>>t;
    auto it=lower_bound(c.edges.begin(),c.edges.end(),Edge{normalized,0});
    while(it!=c.edges.end()&&it->first==normalized){
      Mask z=reflect(it->second<<t,L[k]);
      if(next(z))return true;
      ++it;
    }
    return false;
  }
  bool exists(){
    if(c.edges.empty()||width(c.edges.front().first)>L[0])return false;
    if(g==1){
      int j=-1;
      for(int k=0;k<h;k++)if(M[k]==k&&(j<0||need[k]>need[j]))j=k;
      assert(j>=0);
      if(fits(j,0)&&walk(j,0,1,0))return true;
      for(Mask x:c.fixed){
        int slack=L[j]-width(x);
        if(slack<0)break;
        if(slack%2)continue;
        Mask start=x<<(slack/2);
        if(fits(j,start)&&walk(j,start,1,0))return true;
      }
    }else{
      int j=M[0];
      // Both ends of the first edge nonempty. A forced low bit on both
      // classes precludes slack, since C_j is reversed D_0.
      Mask lower=need[j]?Mask(1)<<(L[0]-1):1;
      auto it=lower_bound(c.edges.begin(),c.edges.end(),Edge{lower,0});
      for(;it!=c.edges.end();++it){
        auto [x,y]=*it;
        if(x>ones(L[0]))break;
        if(!fits(0,x))continue;
        Mask z=reflect(y,L[0]);
        if(fits(j,z)&&walk(j,z,2,x))return true;
      }
    }
    return false;
  }
  // Literal closed-path rule, retaining the relaxed gcd=2 condition.
  // Used on small cases as an independent test of the reflection solver.
  bool literal()const{
    Mask xs[21]={};
    auto step=[&](auto&& self,int t,Mask x)->bool{
      if(t==h/g){
        if(x!=xs[0])return false;
        for(int i=0;i<h;i+=g){
          Mask mirrored=ones(N[i])^reflect(xs[i],N[i]);
          if(mirrored>ones(L[R[i]])||(g==1&&xs[R[i]]!=mirrored))return false;
        }
        return true;
      }
      int j=(t*s)%h,k=(j+s)%h;
      if(x>ones(L[j]))return false;
      xs[j]=x;
      auto from=[&](Mask y){return self(self,t+1,ones(N[k])^(y<<((j+s)/h)));};
      if(!x)return from(0);
      int a=__builtin_ctz(x);
      for(auto edge:c.edges)if((edge.first<<a)==x&&width(edge.first)+a<=L[j]&&from(edge.second<<a))return true;
      return false;
    };
    for(Mask x=1;x<=ones(L[0]);x+=2)if(step(step,0,x))return true;
    return false;
  }
};
Rows build(vector<int> a,vector<int> b){
  int n=a.size();assert(n==int(b.size()));Rows result;
  for(int i=0;i<n;i++){
    int c=a[i]+b[n-1-i],e=b[i]-a[n-1-i];
    result.first.push_back(c+e);result.second.push_back(c-e);
  }
  return result;
}
Rows twice(const Rows& pair){
  int n=pair.first.size();
  vector<int> a(2*n),b(2*n);
  for(int i=0;i<n;i++){
    int x=pair.first[i],y=pair.second[i];a[2*i]=(x+y)/2;b[2*i]=(x-y)/2;
  }
  return build(a,b);
}
void quotient_check(const vector<int>& a,const vector<int>& b,const Catalog& cat,int h){
  int n=a.size();assert(n==int(b.size()));
  for(int i=0;i<n+h*cat.f;i++){
    int sum=0;
    for(int j=0;j<=cat.f;j++)if(i>=j*h&&i-j*h<n)sum+=cat.q(j)*a[i-j*h]-cat.p(j)*b[i-j*h];
    assert(sum%5==0);
  }
  for(int j=0;j<h;j++){
    Mask x=0,y=0;for(int k=j;k<n;k+=h){
      x|=Mask(a[k]!=0)<<((k-j)/h);y|=Mask(b[k]!=0)<<((k-j)/h);
    }
    assert(cat.has(x,y));
  }
}
void controls(){
  vector<int> a(10),b(10);a[0]=a[6]=b[1]=b[4]=1;b[7]=-1;
  Rows pair=build(a,b);
  int good=0,literal=0,closed=0;
  for(int mult:{1,2,4,8}){
    if(mult>1)pair=twice(pair);
    int n=10*mult;
    auto& x=pair.first;auto& y=pair.second;
    vector<int> c(n),d(n);
    for(int i=0;i<n;i++){assert(abs(x[i])==1&&abs(y[i])==1);c[i]=(x[i]+y[i])/2;d[i]=(x[i]-y[i])/2;}
    for(int lag=1;lag<n;lag++){
      int sum=0;for(int i=0;i+lag<n;i++)sum+=x[i]*x[i+lag]+y[i]*y[i+lag];assert(sum==0);
    }
    int s=0;while(!d[s])++s;assert(s==mult&&c[0]==1&&d[s]==1);
    int L=n-s;d.erase(d.begin(),d.begin()+s);c.resize(L);
    vector<int> A(L),B(L);int energy=0;
    for(int i=0;i<L;i++){
      A[i]=(c[i]-c.back()*d[L-1-i])/2;B[i]=(d[i]+c.back()*c[L-1-i])/2;
      energy+=A[i]*A[i]+B[i]*B[i];
    }
    assert(A[0]==1&&B[0]==1&&A.back()==0&&B.back()==0&&energy==n/2);
    for(int h=2;h<=min(L,20);h++)if((3*mult)%h==0&&gcd(h,s)<=2&&(n+h-1)/h<=CAP){
      int f=3*mult/h,W=(L+h-1)/h;
      string P="1"+string(f-1,'0')+"2",Q="1"+string(f-1,'0')+"3";
      Catalog cat(P,Q,W,0);
      quotient_check(c,d,cat,h);quotient_check(A,B,cat,h);
      cat.forward_check(min(11,W));
      Solver test(cat,n,h,s);assert(test.exists());
      if(W<=11)assert(test.literal());
      ++good;
      cout<<"control "<<n<<" h "<<h<<" s "<<s<<" f "<<f<<" supports "<<cat.edges.size()<<endl;
    }
  }
  // Compare the two search algorithms on an unrestricted family of
  // small n, ratios and shifts, including many unsatisfiable cases.
  for(int f=1;f<=4;f++)for(char lead:{'2','3'}){
    string P="1"+string(f-1,'0')+lead,Q="1"+string(f-1,'0')+char('5'-lead+'0');
    Catalog cat(P,Q,10,0);cat.forward_check(10);
    for(int n=10;n<=20;n+=2)for(int h=2;h<=n/2;h++)for(int s=1;s<=n/2;s++)if(gcd(h,s)<=2){
      Solver test(cat,n,h,s);bool first=test.exists();bool second=test.literal();
      assert(first==second);++literal;closed+=first;
    }
  }
  cout<<"genuine controls "<<good<<" literal comparisons "<<literal<<" closed "<<closed<<endl;
}
Rows four(const Rows& F){
  int n=F.first.size();
  vector<int> a(4*n),b(4*n);
  for(int i=0;i<n;i++){a[4*i]=F.first[i];b[4*i+1]=F.second[i];}
  return build(a,b);
}
void exercise(const Rows& pair,int h,int shift,int stretch){
  auto& x=pair.first;
  auto& y=pair.second;
  int n=x.size();assert(n==int(y.size()));
  for(int i=0;i<n;i++)assert(abs(x[i])==1&&abs(y[i])==1);
  for(int lag=1;lag<n;lag++){
    int sum=0;
    for(int i=0;i+lag<n;i++)sum+=x[i]*x[i+lag]+y[i]*y[i+lag];
    assert(!sum);
  }
  int s=0;
  while(s<n&&x[s]==y[s])++s;
  assert(s==shift&&x[s]==1&&x[0]==1);
  int L=n-s;
  vector<int> c(L),d(L),A(L),B(L);
  for(int i=0;i<L;i++){c[i]=(x[i]+y[i])/2;d[i]=(x[i+s]-y[i+s])/2;}
  for(int i=0;i<L;i++){
    A[i]=(c[i]-c.back()*d[L-1-i])/2;
    B[i]=(d[i]+c.back()*c[L-1-i])/2;
  }
  assert(A[0]==1&&B[0]==1&&A.back()==0&&B.back()==0);
  string P(4*stretch+1,'0'),Q(4*stretch+1,'0');
  for(int i=0;i<=4;i++){P[i*stretch]="11023"[i];Q[i*stretch]="14022"[i];}
  int W=(L+h-1)/h;
  Catalog cat(P,Q,W,0);
  quotient_check(c,d,cat,h);
  quotient_check(A,B,cat,h);
  cat.forward_check(min(W,11));
  Solver check(cat,n,h,s);
  assert(check.exists());
  if(W<=11)assert(check.literal());
  Catalog with_bound(P,Q,CAP,15);
  assert(with_bound.rejected>0&&with_bound.rejected<15);
  cout<<"genuine "<<n<<" h "<<h<<" s "<<s<<" gcd "<<gcd(h,s)<<" W "<<W<<" supports "<<cat.edges.size()<<" low "<<with_bound.rejected<<endl;
}
void extra_tests(){
  vector<int> a(10),b(10);a[0]=a[6]=b[1]=b[4]=1;b[7]=-1;
  Rows twenty=twice(build(a,b));
  Rows eighty=four(twenty),left=twice(eighty),right=four(twice(twenty));
  exercise(eighty,8,1,1);
  exercise(left,16,2,1);exercise(right,16,1,1);
  exercise(left,8,2,2);exercise(right,8,1,2);
}

struct Stats{
  long long shifts=0,directions=0,possible=0,visits=0,hits=0;
};
int main(int argc,char**argv){
  controls();extra_tests();if(argc>1&&string(argv[1])=="--test")return 0;
  ofstream out("catalog.txt");assert(out);
  string P,Q;set<pair<string,string>> inputs;
  long long survivors=0,attempts=0,completed=0,nedges=0,shortchecks=0;
  map<int,int> rejects;
  long long first_width[CAP+1]={}, x_width[CAP+1]={};
  Stats byH[21];for(int h=FirstSpacing;h<=LastSpacing;h++)for(int s=1;s<=85;s++)byH[h].shifts+=gcd(h,s)<=2;
  while(cin>>P>>Q){
    assert(inputs.emplace(P,Q).second);
    Catalog c(P,Q,CAP,15);
    attempts+=c.attempts;
    if(c.f<=8){Catalog small(P,Q,10,0);small.forward_check(10);++shortchecks;}
    if(c.rejected){
      ++rejects[c.rejected];
      out<<P<<" "<<Q<<" low "<<c.rejected<<"\n";
    }else{
      ++survivors;nedges+=c.edges.size();completed+=c.completed;
      assert(!c.edges.empty()&&c.minwt==15);
      out<<P<<" "<<Q<<" pass "<<c.completed<<" "<<c.edges.size()<<" "<<hex<<c.signature<<dec<<"\n";
      int w=width(c.edges.front().first);
      ++first_width[w];
      Mask prev=0;
      for(auto [x,y]:c.edges)if(x!=prev){++x_width[width(x)];prev=x;}
      for(int h=FirstSpacing;h<=LastSpacing;h++){
        Stats& stat=byH[h];++stat.directions;
        // A nonzero class zero needs at least w positions in [0,n-s).
        for(int s=1;s<=min(85,169-(w-1)*h);s++)if(gcd(h,s)<=2){
          ++stat.possible;Solver search(c,170,h,s);
          if(search.exists()){
            ++stat.hits;cout<<"PATH "<<P<<" "<<Q<<" h "<<h<<" s "<<s<<endl;
          }
          stat.visits+=search.visits;
        }
      }
    }
    if(inputs.size()%1000==0)cout<<"processed "<<inputs.size()<<" retained "<<survivors<<" joins "<<attempts<<" supports "<<nedges<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
  assert(cin.eof());out.close();assert(out);
  for(int d=1;d<=CAP;d++)cout<<"width "<<d<<" "<<first_width[d]<<" "<<x_width[d]<<endl;
  for(auto it:rejects)cout<<"excluded weight "<<it.first<<" count "<<it.second<<endl;
  cout<<"directions "<<inputs.size()<<" retained "<<survivors<<" joins "<<attempts<<" completions "<<completed<<" edges "<<nedges<<" short_checks "<<shortchecks<<endl;
  cout<<"h shifts cases allowed_by_width visits hits"<<endl;
  for(int h=FirstSpacing;h<=LastSpacing;h++){
    auto& b=byH[h];cout<<h<<" "<<b.shifts<<" "<<b.shifts*b.directions<<" "<<b.possible<<" "<<b.visits<<" "<<b.hits<<endl;
  }
  cout<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
