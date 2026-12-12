// Rational tests for a bound on the limiting fixed-capacity shortfall.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128;
constexpr int G=64, cap=800, K=575;
constexpr I D=10000000000000LL, E=1000000000LL, U=I(1)<<42;
inline void demand(bool x,const char* why){if(!x)throw runtime_error(why);}
inline I up(W a,I b){demand(a>=0&&b>0,"divide");return I((a+b-1)/b);}
struct Row {
  int k,T;
  vector<I> x,H,B;
  I area=0;
  size_t ptr=0;
  void read(istream& in,int r){
    int m=0;
    demand(bool(in>>k>>T>>m)&&k==r&&T>=cap&&T<=50000&&m>=2&&m<=1000,"input");
    for(int j=0;j<m;++j){
       I q,h;
       demand(bool(in>>q>>h)&&0<=q&&q<=cap*G&&0<=h&&h<=U,"action");
       if(j)demand(q>x.back()&&h>=H.back(),"monotone");
       else demand(q==0,"origin");
       while(H.size()>=2){
           size_t n=H.size()-1;
           if((h-H[n])*(x[n]-x[n-1])<(H[n]-H[n-1])*(q-x[n]))break;
           x.pop_back();H.pop_back();
       }
       H.push_back(h);x.push_back(q);
    }
  }
  void mark(int i,I bound,I deficit){
    // bound/E >= Pr(Gamma(k)>i/G); deficit/U >= k-B_k(i/G)
    if(ptr<x.size()&&i==x[ptr]){ B.push_back(k*U-deficit);++ptr;}
    if(i==G*cap){
        demand(deficit<=k*U,"tail");
        // Area upper in units 1/(12 G E), using integral of survival.
        area+=up(W(12)*G*E*deficit,U);
    }else{
        I t=max(I(0),E-4*bound);
        area+=E-I(W(t)*t*t/(W(E)*E));
    }
  }
  I offline() const {
    demand(ptr==x.size(),"absent point");
    // H0 + sum B_i (s_i-s_{i+1}), rounding each nonnegative summand down.
    I p=H[0];I n=x.size();
    for(int i=1;i<n;++i){
        W u=G*(H[i]-H[i-1]);
        I v=x[i]-x[i-1];
        demand(B[i]>=0,"capped expectation");
        if(i==n-1)p+=I(B[i]*u/(U*v));
        else{
            W a=u*(x[i+1]-x[i])-W(G)*(H[i+1]-H[i])*v;
            I b=v*(x[i+1]-x[i]);
            demand(a>=0&&B[i]>=0,"slope or value");
            p+=I((B[i]*a)/(W(U)*b));
        }
    }
    return p;
  }
  I online() const {
    vector<I> v(k+1),l(k+1,x.size()-1);
    const I den=T*G;
    for(int i=0;i<T;++i)for(int j=k;j;--j){
        I price=v[j]-v[j-1],u=l[j];
        demand(0<=price&&price<=2*U,"gap");
        auto go=[&](int b){return (H[b]-H[b-1])*G>price*(x[b]-x[b-1]);};
        while(u&&!go(u))--u;
        while(u+1<I(x.size())&&go(u+1))++u;
        l[j]=u;
        I inc=H[u]*G-x[u]*price;
        demand(inc>=0,"action");
        v[j]+=(inc+den-1)/den;
    }
    return v[k];
  }
  void certify() const {
    I v=online(),p=offline();
    demand(0<=v&&v<p&&p<=U&&area>0,"oracle");
    I c=I(W(k)*(p-v)*E/p);
    I z=c-k*(E/10000), b=min(c,E/2);
    demand(z>0&&W(12)*G*E*z*z>W(area)*b*(E-b),"margin");
    cout<<k<<" "<<T<<" "<<p<<" "<<v<<" "<<area<<" "<<c<<'\n';
  }
};
array<Row,K+1> rows;
void mark_grid(){
  vector<I> c(cap+301);
  for(int i=0;i<=cap*G;++i){
    int t=i/G;
    c[t]=D;
    I total=D;
    for(int j=t-1;j>=0;--j){
        c[j]=I((c[j+1]*(j+1)*G)/i);
        total+=c[j];
    }
    for(int j=t+1;j<=cap+300;++j){
        c[j]=(c[j-1]*i)/(G*j);
        total+=c[j];
    }
    I tail=0,loss=0;
    for(int k=1;k<=K;k++){
        tail+=c[k-1]+(cap+300);
        loss+=tail;
        rows[k].mark(i,up(W(tail)*E,total),up(W(loss)*U,total));
    }
  }
}
int main(int argc,char**argv){
 demand(argc==2,"supply the table");
 ifstream in(argv[1]);
 for(int k=1;k<=K;k++)rows[k].read(in,k);
 in>>ws; demand(in.eof(),"trailing data");
 mark_grid();
 for(int k=1;k<=K;k++){
     try{rows[k].certify();}
     catch(const exception& e){cerr<<"k="<<k<<": "<<e.what()<<endl;return 1;}
     if(k<=10||k%25==0)cout.flush();
 }
}
