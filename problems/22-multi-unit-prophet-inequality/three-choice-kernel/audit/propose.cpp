// Optional floating-point proposals, using the previous three-choice search.
// Nothing here is used in either verifier.
#define main old_main
#include "search.cpp"
#undef main
using namespace adjacent;
static const long long S=10000000000000000LL;

int main(int argc, char** argv){
 if (argc != 3 || (std::string(argv[2])!="13" && std::string(argv[2])!="14")) {
    std::cerr << "usage: propose seed.txt 13|14\n";
    return 1;
 }
 int passes=std::stoi(argv[2]);
 const V H=read_table(argv[1]);
 for(int n=4; n<=215; ++n){
  int m=n-3;
  double c=.32/n;
  V d=init(n,H);
  Layout s(m);
  I order(3*m),previous;
  std::iota(order.begin(),order.end(),0);
  for(int k=0;k<passes;++k) {
     previous=order;
     std::sort(order.begin(),order.end(),[&](int i,int j){return d[i]>d[j];});
     if(k && order==previous)break;
     s.solve(order,m);
     heights(order,s,d,m,c);
  }
  V g(3*m),p(3*m),D(3*m);
  double q=0.,tt=c;
  for(int j=0;j<3*m;++j) {
    int i=order[j];
    p[i]=s.p[j];
    tt+=(p[i]-q)*d[i];
    q=p[i];
    g[i]=tt;
  }
  double x=tt,y=tt*2,v=tt*3;
  for(int j=0;j<m;++j){
     x+=g[j]-p[j]*x;D[j]=x;
     y+=g[m+j]-p[m+j]*(y-x);D[m+j]=y;
     v+=g[2*m+j]-p[2*m+j]*(v-y);D[2*m+j]=v;
  }
  auto fixed1=[&](double a){return llround((long double)a*S);};
  std::cout<<n<<" "<<fixed1(1./s.r)<<" "<<fixed1(tt/v);
  for(int j=0;j<3*m;++j){
    int i=order[j];
    std::cout<<" "<<(i+1)<<" "<<fixed1(s.p[j])<<" "<<fixed1(D[i]/v);
  }
  std::cout<<"\n";
 }
}
