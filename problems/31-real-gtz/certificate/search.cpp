#include <array>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
constexpr int n=40;
using Row=array<double,n>;
Row operator+(Row a,const Row&b){ for(int j=0;j<n;j++)a[j]+=b[j];return a;}
Row operator-(Row a,const Row&b){ for(int j=0;j<n;j++)a[j]-=b[j];return a;}
Row operator*(double c,Row a){for(double&x:a)x*=c;return a;}
double dot(const Row&a,const Row&b){double s=0;for(int j=0;j<n;j++)s+=a[j]*b[j];return s;}
Row q[20],p[20],a[20],b[20],d[20],one;
vector<Row> base;
int at(int i,int j){return 1+3*(i%3)+j%3;}
int f(int i){return (i+10)%20;}
using Cof=array<int,5>;
vector<Cof> cofs;
struct Box{
 double l[20],h[20];
 int state[20]={};
};
using Mask=array<bool,20>;
vector<Mask> masks;
void setup(){
 for(int i=0;i<20;i++){
  q[i][i]=1;
  p[i][i?19+i:0]=1;
 }
 one=q[0];
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(i!=j){
  bool far=i&&j&&(i-1)/3!=(j-1)/3&&(i-1)%3!=(j-1)%3;
  a[i]=a[i]+q[far?j+10:j];a[i+10]=a[i+10]+q[far?j:j+10];
 }
 for(int i=0;i<20;i++){
  b[i]=a[f(i)];
  d[i]=25*a[i]-125*q[i]-5*b[i]+q[f(i)];
 }
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)
  cofs.push_back({at(i,j)+10,at(i+1,j+1),at(i+2,j+2),at(i+1,j+2),at(i+2,j+1)});
 for(int i=2;i<=9;i++)base.push_back(q[1]-q[i]);
 for(auto ij:vector<pair<int,int>>{{1,2},{2,3},{2,4},{4,7}}){
  auto [i,j]=ij;
  base.push_back(q[i]-q[j]);base.push_back(p[i]-p[j]);
 }
 for(int i:{5,6,8,9}){base.push_back(p[1]-p[i]);base.push_back(p[1]+p[i]);}
 for(int k=0;k<=27;k++){
  Mask m{};m[0]=true;
  int r=(k-1)/3%3,s=(k-1)%3;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
   m[at(i,j)]=k==0?true:k<=9?i==r||j!=s:k<=18?j==s||i!=r:i!=r||j!=s;
   m[at(i,j)+10]=k&&i!=r&&j!=s;
  }
  masks.push_back(m);
 }
}
constexpr double eps=1e-9;
// Phase I, tableau columns represent nonnegative variables (q, p+1), plus artificial.
struct LP{
 Row T[1000];int B[1000],C[n],m=0;
 void add(Row z){
  for(int i=20;i<39;i++)z[0]-=z[i];
  z[39]=1;T[m]=z;B[m]=m+n;m++;
 }
 void pivot(int i,int j){
  double sc=1/T[i][j];T[i][j]=-1;for(auto&v:T[i])v*=-sc;
  for(int k=0;k<=m;k++)if(k!=i&&abs(T[k][j])>1.e-12){
   double t=T[k][j];T[k][j]=0;for(int r=0;r<n;r++)T[k][r]+=t*T[i][r];
  }
  swap(B[i],C[j]);
 }
 bool opt(Row obj, Row &z){
  T[m]={};
  for(int j=1;j<n;j++)if(C[j]<39)T[m][j]=obj[C[j]];
  for(int k=0;k<m;k++)if(B[k]<39)T[m]=T[m]+obj[B[k]]*T[k];
  return run(z,false);
 }
 bool solve(Row& z){
  for(int j=1;j<n;j++)C[j]=j;
  T[m]={};T[m][39]=-1;int i=0;
  for(int k=1;k<m;k++)if(T[k][0]<T[i][0])i=k;
  if(T[i][0]<-eps)pivot(i,39);
  return run(z,true);
 }
 bool run(Row &z,bool phase){
  for(int t=0;;t++){
   if(t>450) return false;
   int j=0;
   for(int h=1;h<n;h++)if((phase||C[h]!=39)&&T[m][h]>eps&&(!j||(t<400?T[m][h]>T[m][j]:C[h]<C[j])))j=h;
   if(!j || (phase && T[m][0]>-eps))break;
   int i=-1;double mn=1.e30;
   for(int k=0;k<m;k++)if(T[k][j]<-eps){
    double v=-T[k][0]/T[k][j];
    if(v<mn-1.e-11 || (abs(v-mn)<1.e-11&&(i<0||B[k]<B[i]))){i=k;mn=v;}
   }
   if(i<0)return false;
   pivot(i,j);
  }
  if(phase){
   if(T[m][0]<-1.e-8)return false;
   for(int k=0;k<m;k++)if(B[k]==39){int j=1;for(int h=2;h<n;h++)if(abs(T[k][h])>abs(T[k][j]))j=h; if(abs(T[k][j])>eps)pivot(k,j);}
  }
  z={};z[0]=1;
  for(int k=0;k<m;k++)if(B[k]<39)z[B[k]]=T[k][0];
  for(int j=20;j<39;j++)z[j]-=1;
  return true;
 }
};
thread_local LP lp;
Row low(Box&x,int i,int j,int t){
 double u=t?x.h[i]:x.l[i],v=t?x.h[j]:x.l[j];
 return u*p[j]+v*p[i]-(u*v)*one;
}
Row high(Box&x,int i,int j,int t){
 double u=t?x.h[i]:x.l[i],v=t?x.l[j]:x.h[j];
 return u*p[j]+v*p[i]-(u*v)*one;
}
// The solver proposes multipliers. Lean checks the integer identities.
#include <string>
#include <stdexcept>
#include <fstream>
using I=__int128_t;
constexpr long long D=1LL<<20, DD=D*D;
constexpr I unit=I(1)<<84;
string show(I a){
 if(a<0)return "-"+show(-a);
 if(a<10)return string(1,'0'+a);
 return show(a/10)+char('0'+a%10);
}
using Bit=unsigned long long;
struct Source{ Row r;long long scale; int tag;long long arg; };
struct Combo{string data;Bit use=0;};
Bit bit(int j){return 1ULL<<j;}
Bit used(int tag,int arg){
 if(tag==1000)return bit(arg+20)|bit(arg);
 if(tag==2000){
  auto [k,i,j,r,s]=cofs[arg/8];
  int h=(arg>>2)&1,t=(arg>>1)&1,u=arg&1;
  return bit(i+20*t)|bit(j+20*(h^t))|bit(r+20*u)|bit(s+20*(1^h^u));
 }
 if(tag==3000){
  int h=(arg>>3)&1;
  Bit z=0;
  for(int j=0;j<3;j++){
   int t=(arg>>j)&1,k=at(arg/16,j);
   z |= bit(k+20*t)|bit(k+10+20*(t^h));
  }
  return z;
 }
 if(tag==1100)return bit(arg);
 if(tag==1200)return bit(arg+20);
 return 0;
}
thread_local Source rows[1000];
bool combo(Combo &out,int idx=0,int sign=0,int val=0){
 auto &L=lp;
 I c[n]={};string r;
 Bit use=0;
 if(!idx)c[0]=1;
 else {c[0]=-I(val)*(unit/D);c[19+idx]=sign*unit;}
 for(int j=1;j<n;j++)if(L.C[j]>=n){
  auto &src=rows[L.C[j]-n];
  double k=-L.T[L.m][j];
  if(k<=1.e-17)continue;
  if(!isfinite(k)||k>10000)return false;
  I w=I(k*double(unit)/src.scale+.5);
  if(!w)continue;
  for(int h=0;h<39;h++)c[h]+=w*llround(src.r[h]*src.scale);
  r+=' '+to_string(src.tag)+' '+to_string(src.arg)+' '+show(w);
  use |=used(src.tag,src.arg);
 }
 for(int j=1;j<39;j++)if(c[j]){
  int tag;
  if(j<20){tag=c[j]>0?1:0;if(c[j]>0)c[0]+=c[j];}
  else{tag=c[j]>0?3:2;c[0]+=c[j]>0?c[j]:-c[j];}
  r+=' '+to_string(tag)+' '+to_string(j<20?j:j-19)+' '+show(c[j]>0?c[j]:-c[j]);
 }
 if(c[0]>0)return false;
 if(c[0])r+=" 0 0 "+show(-c[0]);
 out={r,use};
 return true;
}
void add(Row r,int tag,long long arg,long long scale=1){
 rows[lp.m]={r,scale,tag,arg};
 lp.add(r);
}
struct Change{int i,side,v; Combo proof;};
using Group=vector<Change>;
struct Proof{string data;Bit use;};
void form(Box &x){
 lp.m=0;
 for(int i=0;i<(int)base.size();i++){
  int j=i-8;
  if(i<8)add(base[i],4,i+2);
  else if(i<16)add(base[i],7+j%2,j/2);
  else add(base[i],5+(i%2),array<int,4>{5,6,8,9}[(i-16)/2]);
 }
 for(int i=0;i<20;i++){
  if(x.state[i]==1)add(d[i],10,i);
  else if(x.state[i]==2){add(-1*d[i],14,i);add(a[i]-10*q[i],11,i);add(b[i]-25*q[i],12,i);}
  else add(25*a[i]-125*q[i]+q[f(i)],9,i);
  if(!i)continue;
  double l=x.l[i],h=x.h[i];
  add(p[i]-l*one,1100,i,D);add(h*one-p[i],1200,i,D);
  add((l+h)*p[i]-q[i]-l*h*one,1000,i,DD);
  for(double t:{l,h,floor((l+h)*D*.5)/D})add(q[i]-2*t*p[i]+t*t*one,1300+i,llround(t*D),DD);
 }
 for(auto [k,i,j,r,s]:cofs){
  for(int t=0;t<2;t++)for(int u=0;u<2;u++){
   add(high(x,i,j,t)-low(x,r,s,u)-p[k],2000,(k-11)*8+4+t*2+u,DD);
   add(p[k]-low(x,i,j,t)+high(x,r,s,u),2000,(k-11)*8+t*2+u,DD);
  }
 }
 for(int i=0;i<3;i++)for(int t=0;t<8;t++){
  Row A{},B{};
  for(int j=0;j<3;j++){int k=at(i,j);A=A+low(x,k,k+10,(t>>j)&1);B=B+high(x,k,k+10,(t>>j)&1);}
  add(p[10]-A,3000,16*i+t,DD);add(B-p[10],3000,16*i+8+t,DD);
 }
 for(int k=0;k<(int)masks.size();k++){
  bool ok=true;Row g{};
  for(int i=0;i<20;i++)if(masks[k][i])ok &= x.state[i]==1;else g=g+q[i];
  if(ok)add(g-1./160000*one,13,k,160000);
 }
}
// A failed pivot can be bypassed if interval endpoints alone
// contradict a single row. Construct a combination of that row,
// secants, tangents and the signed bounds that cancel its variables.
bool simple(const Box& x, Combo &out) {
 for(int k=0;k<lp.m;k++){
  auto &s=rows[k];
  if(s.tag>=1000&&s.tag<2000)continue;
  double sup=s.r[0];
  for(int j=1;j<=19;j++){
   double l=x.l[j],h=x.h[j];
   sup+=max(s.r[19+j]*l,s.r[19+j]*h)+s.r[j]*(s.r[j]>=0?max(l*l,h*h):l>0?l*l:h<0?h*h:0);
  }
  if(sup>=-1.e-12)continue;
  I c[n]={};
  for(int j=0;j<39;j++)c[j]=I(llround(s.r[j]*s.scale))*DD;
  Bit live=used(s.tag,s.arg);
  string z;
  auto term=[&](int tag,long long a,I w){
   if(!w)return;
   live|=used(tag,a);
   z+=" "+to_string(tag)+" "+to_string(a)+" "+show(w);
  };
  term(s.tag,s.arg,DD);
  for(int j=1;j<20;j++){
   I w=c[j]/DD;
   long long l=llround(x.l[j]*D),u=llround(x.h[j]*D);
   if(w>0){
    term(1000,j,w);
    c[0]-=w*l*u;c[19+j]+=w*D*(l+u);
   }else if(w<0){
    long long t=l>0?l:u<0?u:0;
    term(1300+j,t,-w);
    c[0]-=w*t*t;c[19+j]+=2*w*t*D;
   }
   I y=c[19+j]/D;
   if(y>0){term(1200,j,y);c[0]+=y*u;}
   if(y<0){term(1100,j,-y);c[0]+=y*l;}
  }
  if(c[0]<0){
   term(0,0,-1-c[0]);out={z,live};return true;
  }
 }
 return false;
}
#include <future>
#include <cstdio>
#include <filesystem>
#include <sstream>
#include <pthread.h>
#include <atomic>
#include <mutex>
std::atomic<int> nodes{0},leaves{0},passes{0},updates{0},dep{0},slots{5};
std::mutex io;
bool reserve(){
 int old=slots.fetch_sub(1);
 if (old>0)return true;
 slots++;return false;
}
// Worker stacks on macOS can be smaller than the stack of the main
// thread. Reserve sufficient space even for the depth guard.
template<class F>
std::future<Proof> launch(F f) {
 using Task=std::packaged_task<Proof()>;
 auto task=std::make_unique<Task>(std::move(f));
 auto result=task->get_future();
 pthread_attr_t attr;
 if(pthread_attr_init(&attr))throw std::runtime_error("attributes");
 if(pthread_attr_setstacksize(&attr,16*1024*1024))throw std::runtime_error("stack");
 if(pthread_attr_setdetachstate(&attr,PTHREAD_CREATE_DETACHED))throw std::runtime_error("worker");
 pthread_t th;
 int status=pthread_create(&th,&attr,[](void *arg)->void *{
    std::unique_ptr<Task> self(static_cast<Task*>(arg));
    (*self)();
    return nullptr;
 },task.get());
 pthread_attr_destroy(&attr);
 if(status)throw std::runtime_error("thread creation");
 task.release();
 return result;
}

std::string cache;
std::atomic<unsigned> seq{0},hits{0};
Proof compute(Box x,int depth);
Proof visit(Box x,int depth){
 if(cache.empty()||(depth!=10&&depth!=20&&depth!=36&&depth!=64&&depth!=112))
  return compute(x,depth);
 std::ostringstream key;
 for(int j=0;j<20;j++)
   key<<llround(x.l[j]*D)<<','<<llround(x.h[j]*D)<<','<<x.state[j]<<';';
 auto id=key.str();
 auto path=cache+"/"+std::to_string(std::hash<std::string>{}(id))+".proof";
 {
  std::ifstream in(path);
  std::string header;
  Bit mask;
  if(std::getline(in,header)&&header==id&&in>>mask){
   in.get();
   ++hits;
   return {std::string(std::istreambuf_iterator<char>(in),{}),mask};
  }
 }
 auto proof=compute(x,depth);
 auto tmp=path+"."+std::to_string(seq++)+".partial";
 {
  std::ofstream out(tmp);
  out<<id<<'\n'<<proof.use<<'\n'<<proof.data;
  out.close();
  if(!out)throw std::runtime_error("checkpoint write failed");
 }
 std::filesystem::rename(tmp,path);
 return proof;
}
Proof compute(Box x,int depth){
 int now=++nodes;
 if(now%1000==0||depth<=5){
  std::lock_guard<std::mutex> lock(io);
  cerr<<now<<" max "<<dep<<" depth "<<depth<<" passes "<<passes<<" updates "<<updates<<" cached "<<seq<<" hits "<<hits<<endl;
 }
 int mx=dep.load();while(mx<depth&&!dep.compare_exchange_weak(mx,depth)){}
 vector<Group> trail;
 auto close=[&](Proof pr){
  string initial;
  for(auto it=trail.rbegin();it!=trail.rend();it++){
   string lines;Bit live=pr.use;
   for(auto &a:*it){
    Bit mask=bit(a.i+20*a.side);
    if(!(pr.use&mask))continue;
    live &= ~mask;
   }
   for(auto &a:*it){
    if(!(pr.use&bit(a.i+20*a.side)))continue;
    live|=a.proof.use;
    updates++;
    lines+="B "+to_string(a.i)+" "+to_string(a.side)+" "+to_string(a.v)+a.proof.data+"\n";
   }
   if(!lines.empty())initial=lines+"E\n"+initial;
   pr.use=live;
  }
  return Proof{initial+pr.data,pr.use};
 };
 Row z{};
 for(int rep=0;;rep++){
  passes++;
  form(x);
  if(depth>=24){
   Combo quick;
   if(simple(x,quick)){
    leaves++;
    return close({"L"+quick.data+"\n",quick.use});
   }
  }
  bool solved=lp.solve(z);
  if(!solved){
   Combo proof;
   if(combo(proof)){
    leaves++;
    return close({"L"+proof.data+"\n",proof.use});
   }
   z={};
   for(int i=1;i<20;i++){z[i+19]=.5*(x.l[i]+x.h[i]);z[i]=z[i+19]*z[i+19];}
   break;
  }
  if(rep>=10)break;
  Group g;double big=0;
  for(int i=1;i<20;i++){
   double w=x.h[i]-x.l[i];
   if(w<.00005)continue;
   for(int sign:{1,-1}){
    Row zz{};
    if(!lp.opt(sign*p[i],zz))goto done;
    if(!isfinite(zz[19+i])||abs(zz[19+i])>1.001)goto done;
    int v=int(ceil(sign*zz[19+i]*D))+2;
    double val=double(v)/D;
    double imp=(sign==1?x.h[i]:-x.l[i])-val;
    if(imp>.06*w&&imp>0.000005){
     Combo h;
     if(!combo(h,i,sign,v))continue;
     big=max(big,imp);
     g.push_back({i,sign==1,sign*v,h});
    }
   }
  }
done:
  if(big<.03&&(big<.0001||rep>=4))break;
  for(auto& a:g)(a.side?x.h:x.l)[a.i]=double(a.v)/D;
  trail.push_back(std::move(g));
 }
 double score=0;int k=0;
 for(int i=0;i<20;i++)if(!x.state[i]){
  double v=min(-dot(d[i],z)/125,max(z[i]-dot(a[i],z)/10,z[i]-dot(b[i],z)/25));
  if(z[i]>.365)v=max(v,0.005*z[i]);
  if(v>score){score=v;k=i;}
 }
 if(score>.00001){
  Proof l,r;
  if(depth<28&&reserve()){
   Box y=x;y.state[k]=2;
   auto job=::launch([y,depth](){auto pr=visit(y,depth+1);slots++;return pr;});
   x.state[k]=1;l=visit(x,depth+1);r=job.get();
  }else{
   x.state[k]=1;l=visit(x,depth+1);
   x.state[k]=2;r=visit(x,depth+1);
  }
  return close({"A "+to_string(k)+"\n"+l.data+r.data,l.use|r.use});
 }
 score=-1;k=0;
 for(int i=1;i<20;i++){
  if(x.h[i]-x.l[i]<2./D)continue;
  double t=dot(p[i],z),v=abs(z[i]-t*t);
  v=(v+.01*(x.h[i]-x.l[i])*(x.h[i]-x.l[i]))*(i<10?1:i==10?.1:.45);
  if(v>score){score=v;k=i;}
 }
 if(depth>300||!k){
  cerr<<"no proof at "<<depth<<"\n";
  for(int i=0;i<20;i++)cerr<<i<<" "<<x.l[i]<<" "<<x.h[i]<<" "<<z[i]<<" "<<x.state[i]<<"\n";
  exit(1);
 }
 int m=int(floor((x.h[k]+x.l[k])*D/2));
 if(m==0 && x.h[k]>.008 && x.l[k]<-.008) m=int(floor(x.h[k]*D/8));
 Box y=x;y.l[k]=double(m)/D;x.h[k]=double(m)/D;
 Proof l,r;
 if(depth<28&&reserve()){
  auto job=::launch([y,depth](){auto pr=visit(y,depth+1);slots++;return pr;});
  l=visit(x,depth+1);r=job.get();
 }else{
  l=visit(x,depth+1);
  if(!(l.use&bit(k+20)))return close(l);
  r=visit(y,depth+1);
 }
 if(!(l.use&bit(k+20)))return close(l);
 if(!(r.use&bit(k)))return close(r);
 return close({"S "+to_string(k)+" "+to_string(m)+"\n"+l.data+r.data,
               (l.use&~bit(k+20))|(r.use&~bit(k))});
}
int main(int argc,char**argv){
 if(argc>2)return 2;
 if(argc==2){
   cache=argv[1];
   std::filesystem::create_directories(cache);
 }
 setup();
 Box x;
 for(int i=0;i<20;i++){x.l[i]=-1;x.h[i]=1;}
 x.l[0]=1;x.l[1]=.734375;x.state[0]=x.state[1]=1;
 for(int i:{2,3,4,7})x.l[i]=0;
 auto pr=visit(x,0);
 cerr<<nodes<<" leaves "<<leaves<<" max "<<dep<<" passes "<<passes<<" updates "<<updates<<" cached "<<seq<<" hits "<<hits<<endl;
 cout<<pr.data;
 cout.flush();
 return cout ? 0 : 1;
}
