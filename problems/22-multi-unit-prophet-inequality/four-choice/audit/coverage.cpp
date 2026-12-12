#include <array>
#include <set>
#include <vector>
#include <map>
#include <iostream>
#include <fstream>
#include <cmath>
#include <iomanip>
#include <algorithm>
#include <cassert>
using namespace std;
using R=long double; using V=array<R,4>; using M=array<V,4>;
V operator+(V a,V b){ for(int j=0;j<4;++j) a[j]+=b[j];return a; }
V operator-(V a,V b){ for(int j=0;j<4;++j) a[j]-=b[j];return a; }
V operator*(R k,V a){for(auto& y:a) y*=k;return a;}
V hadamard(V a,V b){for(int j=0;j<4;++j) a[j]*=b[j];return a;}
V operator*(const M& a,V b){V y={};for(int j=0;j<4;++j)for(int i=0;i<=j;++i)y[j]+=a[j][i]*b[i];return y;}
V diff(V a){for(int j=3;j;--j)a[j]-=a[j-1];return a;}
R norm(V a){R m=0;for(auto u:a)m=max(m,fabsl(u));return m;}
R pos(R x){return max(0.L,x);}
constexpr int T=360,U=10000000;
constexpr R dt=1.L/T;
struct Interval{
  V r={};M S={},J={};
  V A(V y) const {return -1.L*hadamard(r,diff(y));}
  void prepare(){
    // Uniformize at 22 and sum nonnegative probabilities, avoiding cancellation.
    constexpr int N=25; R prob[N+1]={},tail[N+1]={};
    prob[0]=expl(-22*dt);
    for(int i=1;i<=N;i++)prob[i]=prob[i-1]*22*dt/i;
    for(int i=N-1;i>=0;--i)tail[i]=tail[i+1]+prob[i+1];
    for(int c=0;c<4;c++){
      V t={};t[c]=1;
      for(int i=0;i<N;i++){
        for(int j=c;j<4;j++){
          S[j][c]+=t[j]*prob[i];
          J[j][c]+=t[j]*tail[i]/22;
        }
        t=t+(1.L/22)*A(t);
      }
    }
  }
};
array<Interval,T>a;
struct Result {R v,w,e;};
Result evaluate(R x){
  V v={},w={},prev={},fl={},dl={}; R e=0,prevf=0;
  for(int k=0;k<T;k++){
    auto& I=a[k]; V g=I.r;
    for(R& y:g)y=min(x,y);
    V d=g+I.A(v),f=-1.L*I.A(d),dw=I.A(w)+.5L*f;
    R af=norm(I.A(f)),m2=norm(I.A(dw+.5L*f))+22*dt*af;
    R q=0,p=0;
    if(k==0)prev=I.r;
    for(int j=0;j<4;j++){
      q=max(q,(prev[j]-I.r[j])*pos(diff(dl)[j]+2*dt*prevf));
      p=max(p,prev[j]*pos(-diff(dw)[j]+2*dt*m2));
    }
    e+=dt*af/8+(k?norm(f-fl)/8+q/4:0)+dt*p;
    v=I.S*v+I.J*g;
    w=I.S*(w+(.5L*dt)*f);
    dl=g+I.A(v);fl=-1.L*I.A(dl);
    prev=I.r;prevf=norm(f);
  }
  return {v[3],w[3],e};
}
R B(R x){return 4-expl(-x)*(4+x*(3+x*(1+x/6)));}
R Y(R x){return powl(x,5)*expl(-x)/12;}
R finite(R x,int n){
  V v={};
  for(int i=0;i<n;i++){
    int start=(i*T)/n,end=((i+1)*T-1)/n;
    V cutoff={};
    for(int t=start;t<=end;t++){
      int width=min((t+1)*n,(i+1)*T)-max(t*n,i*T);
      cutoff=cutoff+((R)width/(n*T))*a[t].r;
    }
    V g=cutoff;for(auto& y:g)y=min(y,x/n);
    v=v+g-hadamard(cutoff,diff(v));
  }
  return v[3];
}
R prophet(R x,int n){
  R p=x/n,q=1-p,y=powl(q,n),b=4;
  for(int k=0;k<4;k++){
    b-=(4-k)*y;
    y*=p*(n-k)/(q*(k+1));
  }
  return b;
}
int main(){
  cout<<setprecision(18);
  ifstream in("../rates.txt");set<int> knots={0,22*U};
  for(int j=0;j<4;j++)for(int k=0;k<T;k++){
    int u;in>>u;assert(in);
    knots.insert(u);
    a[k].r[j]=u/(R)U;
    assert(u>U/2000 && u<22*U);
    if(k)assert(a[k-1].r[j]>=a[k].r[j]);
    if(j)assert(a[k].r[j]>a[k].r[j-1]);
  }
  int u;assert(!(in>>u));
  for(auto& i:a)i.prepare();
  map<int,Result> vals;
  R maxerr=0,xerr=0,cv=5,xv=0,cw=5,xw=0;
  for(auto z:knots){
    R x=z/(R)U;auto q=vals[z]=evaluate(x);
    if(x && q.e/min(x,1.L)>maxerr){maxerr=q.e/min(x,1.L);xerr=x;}
  }
  cout<<"interval knots including endpoints "<<knots.size()<<", max E/s "<<maxerr<<" at "<<xerr<<endl;
  auto q=vals[22*U];
  cout<<"saturation "<<q.v<<" "<<q.w<<" "<<q.e<<endl;
  auto mesh=knots;for(int z=0;z<=22*U;z+=U/2000)mesh.insert(z);
  for(int z:mesh)if(z){
    R x=z/(R)U;auto high=vals.lower_bound(z),low=prev(high);
    R t=(z-low->first)/(R)(high->first-low->first);
    R v=(1-t)*low->second.v+t*high->second.v,w=(1-t)*low->second.w+t*high->second.w;
    R b=B(x),y=Y(x);
    if(v/b<cv){cv=v/b;xv=x;}
    if((w-.89454L*y)/b<cw){cw=(w-.89454L*y)/b;xw=x;}
  }
  cout<<"mesh positives "<<mesh.size()-1<<" min v/B "<<cv<<" at "<<xv<<" min (w-.89454Y)/B "<<cw<<" at "<<xw<<endl;
  cout<<"reward "<<flush;
  ifstream h("../h.txt");
  int prevh=0;h>>prevh;R r=prevh;
  for(int i=1;i<=2070;i++){
    int H;h>>H;assert(h && H>=prevh && H<2000000000);
    r+=90.L*(H-prevh)*(B(i/90.L)-B((i-1)/90.L));prevh=H;
  }
  assert(!(h>>u));
  cout<<r/1e9L<<endl;
  for(int n:{1800,1801,1979,1980,2159,2160,12347}){
    R sat=1e6,coverage=1e6,offline=1e6;
    int m=0;
    for(R x:{.00001L,.0005L,.0053285L,.25L,1.L,2.5L,4.L,7.23L,11.L,20.L,22.L,xerr,xv,xw}){
      auto e=evaluate(x);R f=finite(x,n),p=prophet(x,n);
      sat=min(sat,((f-e.v)*n*n-e.w*n+e.e)/min(x,1.L));
      coverage=min(coverage,f/p);
      offline=min(offline,((B(x)-p)*n*n+Y(x)*n)/min(x,1.L)+200);
      ++m;
    }
    cout<<"finite cases "<<m<<" n "<<n<<" min scaled lower slack "<<sat<<" min coverage "<<coverage<<" min scaled offline slack "<<offline<<endl;
    assert(sat>0 && coverage>.89454L && offline>0);
  }
}
