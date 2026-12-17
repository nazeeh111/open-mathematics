// Orbit half-differences at length 111 with a prescribed quadratic power.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
void need(bool b){if(!b){cerr<<"failed check\n";exit(2);}}
using Row=array<int,13>;
struct Field{
 int p,iv37,i2,sq[4000],iv[4000],r[37],delta;
 int red(int x)const{x%=p;return x<0?x+p:x;}
 void init(int m){
    p=m;
    for(int i=2;i*i<=p;i++)need(p%i!=0);
    int b=2;
    for(;;b++){
      int v=1;for(int j=0;j<37;j++){r[j]=v;v=v*b%p;}
      if(v==1)break;
      need(b<p);
    }
    fill_n(sq,p,-1);sq[0]=0;
    iv[1]=1;
    for(int t=1;t<p;t++){
      if(t>1)iv[t]=p-p/t*iv[p%t]%p;
      sq[t*t%p]=t;
    }
    iv37=iv[37];i2=iv[2];delta=0;
    for(int k=0,z=1;k<36;k++,z=2*z%37)delta=red(delta+(k%2?-1:1)*r[z]);
    need(delta*delta%p==37);
 }
};
static vector<Field> fields;
struct Trial{
 int j,which,line,T,b,h,K,sr,sp;
 int d,half,v0,idx[37],gen[12];
 Row x{},y{};
 int m[10][12][12],tar[10][2];
 I count[5]{};
 int W[12],P[12],Q[12],sign,trial;
 bool read(){
    if(!(cin>>line))return false;
    cin>>j>>which>>T>>b>>h>>K>>sr>>sp;need(bool(cin));
    need(h>=3&&36%h==0&&sr!=0);
    d=36/h;half=(h%2?d/2:d);
    idx[0]=d;
    for(int k=0,z=1;k<36;k++,z=2*z%37){idx[z]=k%d;if(k<d)gen[k]=z;}
    v0=sr*sr-sr*sp+sp*sp;
    need(37*K==18*T+v0);
    for(int l=0;l<int(fields.size());l++){
       auto& f=fields[l];int p=f.p;
       for(int i=0;i<d;i++){
          for(int c=0;c<d;c++)m[l][i][c]=0;
          for(int r=1;r<37;r++){
             int& v=m[l][i][idx[r]];
             v=(v+f.r[r*gen[i]%37])%p;
          }
       }
       for(int i=0;i<2;i++)tar[l][i]=f.red(2*T+(i?-2:2)*b*f.delta);
    }
    return true;
 }
 void full(){
    int r=0,s=0,a=0;
    for(int k=0;k<37;k++){
       int i=idx[k];r+=x[i];s+=y[i];a+=x[i]*x[i]-x[i]*y[i]+y[i]*y[i];
    }
    if(r!=sr||s!=sp||a!=K)return;
    count[3]++;
    for(int k=0;k<d;k++){
       int s0=0,s1=0;
       for(int i=0;i<37;i++){
         int p=idx[i],q=idx[(i+gen[k])%37];
         s0+=x[p]*x[q]-x[p]*y[q]+y[p]*y[q];s1+=y[p]*x[q]-x[p]*y[q];
       }
       if(s1||36*s0!=v0-K+((k+sign)%2?-18:18)*b)return;
    }
    count[4]++;
    cout<<"hit "<<line<<" "<<which<<" "<<sign;
    for(int i=0;i<=d;i++)cout<<" "<<x[i]<<" "<<y[i];
    cout<<"\n";
 }
 void lift(int n){
    auto& f=fields[trial];int p=f.p;
    if(n<half){
       for(int e=1;e>=-1;e-=2){
          W[n]=e*P[n];if(half<d)W[n+half]=e*Q[n];lift(n+1);if(!P[n])break;
       }
       return;
    }
    count[2]++;
    // W denotes the Fourier transform of 2Y-X.
    int z=2*sp-sr;
    for(int i=0;i<d;i++)z+=W[i]*h;
    y[d]=f.red((f.red(z)*f.iv37%p+x[d])*f.i2);
    if(y[d]>p/2)y[d]-=p;
    if(abs(y[d])>3||abs(x[d]-y[d])>3||(y[d]-sp)%h)return;
    for(int i=0;i<d;i++){
       int v=2*sp-sr;
       for(int k=0;k<d;k++)v+=W[k]*m[trial][k][(i+18)%d];
       y[i]=f.red((f.red(v)*f.iv37%p+x[i])*f.i2);
       if(y[i]>p/2)y[i]-=p;
       if(abs(y[i])>3||abs(x[i]-y[i])>3)return;
    }
    full();
 }
 bool local(int l){
    auto& f=fields[l];int p=f.p;
    if(!tar[l][0]||!tar[l][1])return false;
    bool retry=false;
    for(int k=0;k<half;k++){
       int u=x[d],v=u;
       for(int i=0;i<d;i++)u+=m[l][k][i]*x[i];
       u=f.red(u);
       if(half==d){
          int z=f.sq[f.red(tar[l][(k+sign)%2]-3*u*u)];
          if(z<0)return true;
          P[k]=z;
       }else{
          for(int i=0;i<d;i++)v+=m[l][k+half][i]*x[i];
          v=f.red(v);
          if(!u||!v){
             if(u!=v)return true;
             retry=true;continue;
          }
          int r=u*v%p;
          int z=f.sq[f.red(f.red(tar[l][(k+sign)%2]-3*r)*r)];
          if(z<0)return true;
          P[k]=z*f.iv[v]%p;
          Q[k]=z*f.iv[u]%p;
       }
    }
    if(retry)return false;
    if(l<2)return false;
    trial=l;lift(0);return true;
 }
 void screen(){
    count[1]++;
    for(sign=0;sign<2;sign++){
        bool done=false;
        for(int l=0;l<int(fields.size())&&!done;l++)done=local(l);
        need(done);
    }
 }
 void rec(int k,int prev,int sum,int rem){
    int n=d-k;
    if(rem<0||sum*sum>rem*n||abs(sum)>3*n)return;
    if(!n){
       if(d%prev==0)screen();return;
    }
    for(int v=k?x[k-prev]:-3;v<=3;v++){
       x[k]=v;
       rec(k+1,!k||x[k-prev]!=v?k+1:prev,sum-v,rem-v*v);
    }
 }
 void run(){
    for(int a=-3;a<=3;a++)if((sr-a)%h==0){
       int best=999;
       for(int y0=-3;y0<=3;y0++)if(abs(a-y0)<=3&&(sp-y0)%h==0){
          int n=a*a-a*y0+y0*y0;
          if((K-n)%h==0&&K>=n)best=min(best,n);
       }
       if(best>K)continue;
       x[d]=a;count[0]++;
       rec(0,1,(sr-a)/h,(4*(K-best))/(3*h));
    }
    cout<<"done "<<line<<" "<<which;for(auto v:count)cout<<" "<<v;cout<<endl;
 }
};
int main(){
 for(int p=38;p<3000&&fields.size()<9;p+=37){
    bool b=true;for(int j=2;j*j<=p;j++)if(p%j==0)b=false;
    if(b){fields.emplace_back();fields.back().init(p);}
 }
 for(;;){Trial t;if(!t.read())break;t.run();}
}
