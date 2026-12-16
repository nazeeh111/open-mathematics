// Discovery only. Relaxed reflections in the sign set and the Fourier
// power equations. Use a separate integer checker on every saved record.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

static void demand(bool p) { if(!p) { cerr<<"projection test failed\n"; exit(2); } }
using U=uint64_t;
using V=vector<double>;
using I=vector<int>;
struct Rand {
 U state;
 double sample() {
  U z=(state+=0x9e3779b97f4a7c15ULL);
  z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
  z=(z^(z>>27))*0x94d049bb133111ebULL;
  z^=z>>31;
  return double(z>>11)*0x1.0p-52-1.0;
 }
};
struct Transform {
 int n,m,h;
 vector<I> orbits;
 I idx,weight;
 struct Band { int start,dim; double target; };
 vector<Band> bands;
 // Both arrays have one column per input coordinate.
 vector<V> ft,rev;
 Transform(int N,int unit):n(N),h(1),idx(n,-1) {
  demand(n%2==1&&n>=3&&n<=333&&unit>=1&&unit<n&&gcd(unit,n)==1);
  for(int i=0;i<n;i++) if(idx[i]<0) {
   int p=i;
   I v;
   do {idx[p]=int(orbits.size());v.push_back(p);p=p*unit%n;} while(p!=i);
   h=max(h,int(v.size()));weight.push_back(int(v.size()));orbits.push_back(v);
  }
  m=int(orbits.size());
  for(auto w:weight)demand(w==1||w==h);
  ft=rev=vector<V>(m,V(m,0.0));
  V c(n),s(n);double pi=acos(-1.0);
  for(int k=0;k<n;k++){c[k]=cos(2*pi*k/n);s[k]=sin(2*pi*k/n);}
  int pos=0;
  for(int f=0;f<m;f++) {
   int k=orbits[f][0];
   int opp=idx[(n-k)%n];
   if(opp<f)continue;
   int dim=opp==f?1:2;
   int w=dim*weight[f];
   bands.push_back({pos,dim,sqrt(double(w)*(k==0?1:2*n+2)/n)});
   demand(pos+dim<=m);
   for(int j=0;j<m;j++) {
    double re=0,im=0;
    for(int i:orbits[j]){int a=i*k%n;re+=c[a];im+=s[a];}
    double q=sqrt(double(w)/n);
    ft[j][pos]=q*re;rev[pos][j]=q*re/weight[j];
    if(dim==2){ft[j][pos+1]=q*im;rev[pos+1][j]=q*im/weight[j];}
    else demand(abs(im)<1.e-8);
   }
   pos+=dim;
  }
  demand(pos==m);
  V x(m),y(m),z(m);
  Rand rand{9237};
  for(double& a:x)a=rand.sample();
  apply(ft,x,y); apply(rev,y,z);
  for(int i=0;i<m;i++)demand(abs(z[i]-x[i])<1.e-9);
 }
 static void apply(const vector<V>& mat,const V& in,V& out) {
  int k=int(mat.size());
  fill(out.begin(),out.end(),0.0);
  for(int i=0;i<k;i++){
   double d=in[i];auto& q=mat[i];
   for(int j=0;j<k;j++)out[j]+=d*q[j];
  }
 }
 void spectrum(V& u,V& v)const {
  u[0]=v[0]=bands[0].target;
  for(size_t k=1;k<bands.size();k++) {
   auto f=bands[k];int i=f.start;
   double r=u[i]*u[i]+v[i]*v[i];
   if(f.dim==2)r+=u[i+1]*u[i+1]+v[i+1]*v[i+1];
   if(r<1.e-40){u[i]=f.target;v[i]=0;if(f.dim==2)u[i+1]=v[i+1]=0;continue;}
   double fac=f.target/sqrt(r);
   u[i]*=fac;v[i]*=fac;
   if(f.dim==2){u[i+1]*=fac;v[i+1]*=fac;}
  }
 }
 // Negative support discrepancy. The score is integral and each
 // nonzero lag is included once up to an overall sign.
 int score(const V& a,const V& b)const {
  int total=0;
  for(int s=1;s<=n/2;s++) {
   int r=2;
   for(int j=0;j<n;j++){
    int i=idx[j],k=idx[(j+s)%n];
    r+=int(a[i]*a[k]+b[i]*b[k]);
   }
   demand(r%4==0);
   total+=(r/4)*(r/4);
  }
  return total;
 }
 double defect(const V& u,const V& v)const{
  // Parseval on the joint spectral errors.
  double sum=0;
  for(auto b:bands)if(b.start){
   int i=b.start;
   double a=u[i]*u[i]+v[i]*v[i];
   if(b.dim==2)a+=u[i+1]*u[i+1]+v[i+1]*v[i+1];
   double x=a/(b.target*b.target)-1;
   sum+=x*x*b.target*b.target;
  }
  return sum*(2*n+2)/32;
 }
};

struct Bin {
 I single,big;
 int h=1,n=0;
 // Exact closest sign word with this sum on these prescribed orbits.
 // Try each feasible number of singleton sites. Sort only near the
 // boundary when most of the negative support is forced in count.
 int lo=0,hi=0;
 vector<pair<int,int>> counts;
 void prepare(const Transform& f,int t,int size,int target) {
  h=f.h;
  for(int i=0;i<f.m;i++)if(f.orbits[i][0]%size==t){
   for(int a:f.orbits[i])demand(a%size==t);
   (f.weight[i]==1?single:big).push_back(i);
   n+=f.weight[i];
  }
  demand((n-target)%2==0);
  for(int j=0;j<=int(big.size());j++){
   int k=(n-target)/2-h*j;
   if(k>=0&&k<=int(single.size()))counts.emplace_back(k,j);
  }
  demand(!counts.empty());
  lo=counts.front().second;hi=counts.back().second;
 }
 void choose(const V& x,V& word) {
  auto by=[&](int i,int j){return x[i]<x[j]||(x[i]==x[j]&&i<j);};
  int k=counts.front().first,l=lo;
  if(counts.size()==1){
   if(k&&k<int(single.size()))nth_element(single.begin(),single.begin()+k,single.end(),by);
  }else sort(single.begin(),single.end(),by);
  if(lo&&lo<int(big.size()))nth_element(big.begin(),big.begin()+lo,big.end(),by);
  if(hi!=lo){
   if(hi<int(big.size()))nth_element(big.begin()+lo,big.begin()+hi,big.end(),by);
   sort(big.begin()+lo,big.begin()+hi,by);
   double r=0,best=0;
   for(int i=lo;i<hi;i++){
    r+=h*x[big[i]];
    int a=counts.front().first-h*(i-lo);
    for(int j=1;j<=h;j++)r-=x[single[a-j]];
    if(r<best){best=r;k=a-h;l=i+1;}
   }
  }
  for(int i=0;i<int(single.size());i++)word[single[i]]=i<k?-1:1;
  for(int i=0;i<int(big.size());i++)word[big[i]]=i<l?-1:1;
 }
};
using Pair=array<V,2>;
static Pair blank(int m){return {V(m),V(m)};}
static void reset(Pair& x,Rand& rng){for(auto& w:x)for(double& a:w)a=rng.sample();}
static void search(int n,int h,U seed,int steps,int run,int beta,int cls) {
 Transform f(n,h);
 Rand rng{seed};
 int m=f.m;
 Pair x=blank(m),s=blank(m),v=blank(m),u=blank(m),b=blank(m),best=blank(m);
 int keep=1000000000,when=0;
 const int triples[9][6]={{-1,-1,3,-11,-5,17},{-5,3,3,13,-15,3},{-5,1,5,-13,-1,15},
    {-5,-1,7,-15,5,11},{-5,-3,9,-5,-9,15},{-5,-5,11,-13,5,9},{-7,-3,11,-13,7,7},
    {-9,-1,11,-11,1,11},{-9,-1,11,-7,-5,13}};
 demand(-1<=cls&&cls<9&&(cls==-1||n==333)&&run>0&&steps>0&&steps<=1000000000);
 int d=cls<0?1:3;
 vector<Bin> bins[2];
 for(int i=0;i<2;i++){
  bins[i].resize(d);
  for(int t=0;t<d;t++)bins[i][t].prepare(f,t,d,cls<0?1:triples[cls][3*i+t]);
 }
 int it=0;
 for(it=1;it<=steps;it++){
  if((it-1)%run==0)reset(x,rng);
  for(int i=0;i<2;i++){
   for(auto& bin:bins[i])bin.choose(x[i],s[i]);
   for(int j=0;j<m;j++)v[i][j]=2*s[i][j]-x[i][j];
   Transform::apply(f.ft,v[i],u[i]);
  }
  f.spectrum(u[0],u[1]);
  double error=0;
  for(int i=0;i<2;i++){
   Transform::apply(f.rev,u[i],b[i]);
   for(int j=0;j<m;j++){
    double a=b[i][j]-s[i][j]; x[i][j]+=beta*0.001*a;
    error+=a*a*f.weight[j];
   }
  }
  // A fixed point with a sign solution has zero residual. Also
  // take regular samples, even if the iteration is not converging.
  if(error<1.0||it==1||it%32==0||it==steps){
   for(int i=0;i<2;i++)Transform::apply(f.ft,s[i],u[i]);
   double r=f.defect(u[0],u[1]);
   if(r<keep-0.5) {
    int q=f.score(s[0],s[1]);
    demand(abs(q-r)<1.e-4);
    keep=q;when=it;best=s;
    if(q==0)break;
   }
  }
 }
 demand(when>0&&f.score(best[0],best[1])==keep);
 cout<<n<<" "<<h<<" "<<seed<<" "<<steps<<" "<<run<<" "<<beta<<" "<<cls<<" "<<min(it,steps)<<" "<<when<<" "<<keep<<"\n";
 for(auto& w:best){
  int total=0;
  for(int j:f.idx){cout<<(w[j]>0?'+':'-');total+=int(w[j]);}
  demand(total==1);
  cout<<"\n";
 }
}
int main(int argc,char** argv){
 demand(argc==8);
 search(atoi(argv[1]),atoi(argv[2]),strtoull(argv[3],nullptr,10),atoi(argv[4]),atoi(argv[5]),atoi(argv[6]),atoi(argv[7]));
}
