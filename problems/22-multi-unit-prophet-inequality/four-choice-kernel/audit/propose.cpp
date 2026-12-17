// Floating-point search only. Uses the proposal routines of four-choice/search.cpp.
// In a temporary copy use the tighter tolerances given in search.sh.
#define main original_driver
#include "search.cpp"
#undef main
using namespace adjacent;
static const long long S=10000000000000000LL;
int main(int argc,char** argv){
 if(argc!=5){std::cerr<<"usage: propose seed.txt passes first last\n";return 1;}
 int passes=std::stoi(argv[2]);
 const V H=read_table(argv[1]);
 for(int n=std::stoi(argv[3]); n<=std::stoi(argv[4]); ++n){
  int m=n-4;
  if (m<1||m>1000)return 2;
  double c=H[0]/n;
  V d=init(n,H);
  Layout s(m);
  I order(4*m),previous;
  std::iota(order.begin(),order.end(),0);
  for(int k=0;k<passes;++k) {
     previous=order;
     std::sort(order.begin(),order.end(),[&](int i,int j){return d[i]>d[j];});
     if(k && order==previous)break;
     s.solve(order,m);
     heights(order,s,d,m,c);
  }
  V g(4*m),p(4*m),D(4*m);
  double q=0.,tt=c;
  for(int j=0;j<4*m;++j) {
    int i=order[j];
    p[i]=s.p[j];
    tt+=(p[i]-q)*d[i];
    q=p[i];
    g[i]=tt;
  }
  double w[5]={0,tt,2*tt,3*tt,4*tt};
  for(int j=0;j<m;++j) for(int i=0;i<4;i++){
     int o=i*m+j;
     w[i+1]+=g[o]-p[o]*(w[i+1]-w[i]);
     D[o]=w[i+1];
  }
  auto fixed1=[&](double a){return llround((long double)a*S);};
  std::cout<<n<<" "<<fixed1(1./s.r)<<" "<<fixed1(tt/w[4]);
  for(int j=0;j<4*m;++j){
    int i=order[j];
    std::cout<<" "<<(i+1)<<" "<<fixed1(s.p[j])<<" "<<fixed1(D[i]/w[4]);
  }
  std::cout<<std::endl;
 }
}
