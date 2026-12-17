// Independent mixed-power test in a single field of residue characteristic 13.
// Project onto the shortest of the three differences. Retain both square roots.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using I=int64_t;
using Dig=array<uint8_t,6>;
using Row=array<int,37>;
const int field=4826809,order=field-1;
int h3[37],h6[37],g[12],modtab[37][37],logtable[field];
Dig powers[field-1];
void require(bool b){if(!b){cerr<<"invalid field computation\n";exit(2);}}
int md(int a){int b=a%13;return b<0?b+13:b;}
int small(int n){int k=md(n);return k>6?k-13:k;}
int idx(const Dig& a){
   int i=0;for(auto it=a.rbegin();it!=a.rend();it++)i=i*13+*it;return i;
}
int tensor[6][6][6];
Dig times(Dig x,Dig y){
   Dig w{};
   for(int i=0;i<6;i++){
      int c=0;
      for(int j=0;j<6;j++)for(int k=0;k<6;k++)c+=tensor[i][j][k]*x[j]*y[k];
      w[i]=md(c);
   }
   return w;
}
Dig unit(){Dig a;a.fill(12);return a;}
Dig power(Dig v,int n){
   Dig w=unit();
   while(n){
      if(n%2)w=times(w,v);
      n/=2;if(n)v=times(v,v);
   }
   return w;
}
void start(){
   h3[0]=h6[0]=-1;
   for(int i=0,j=1;i<36;i++,j=2*j%37){
      h3[j]=i%12;h6[j]=i%6;if(i<12)g[i]=j;
      if(i>0)require(j!=1);
   }
   for(int k=0,p=1;k<36;k++,p=13*p%37)require(!k||p!=1);
   for(int i=0;i<6;i++)for(int j=1;j<37;j++)for(int k=1;k<37;k++){
      tensor[i][h6[j]][h6[k]]+=((j+k)%37==g[i])-((j+k)%37==0);
   }
   vector<int> primes;
   int z=order;
   for(int d=2;d<=z;d++)if(z%d==0){primes.push_back(d);while(z%d==0)z/=d;}
   Dig a{};
   for(int t=1;;t++){
      for(int k=0,n=t;k<6;k++){a[k]=n%13;n/=13;}
      if(all_of(primes.begin(),primes.end(),[&](int p){return power(a,order/p)!=unit();}))break;
   }
   int mat[6][6]{};
   for(int i=0;i<6;i++){
      Dig e{};e[i]=1;auto y=times(e,a);
      for(int k=0;k<6;k++)mat[k][i]=y[k];
   }
   fill_n(logtable,field,-1);
   Dig y=unit();
   for(int i=0;i<order;i++){
      int n=idx(y);require(n&&logtable[n]<0);
      logtable[n]=i;powers[i]=y;
      Dig t{};
      for(int j=0;j<6;j++){
         int v=0;for(int k=0;k<6;k++)v+=mat[j][k]*y[k];t[j]=v%13;
      }
      y=t;
   }
   require(y==unit());cerr<<"generator "<<idx(a)<<endl;
   for(int j=0;j<37;j++)for(int k=0;k<37;k++)modtab[j][k]=(j+k)%37;
}
using Code=array<int,26>;
struct Audit{
 int id,col,T,b,h,E,r,p,logs[2],s[3];
 Row D{},B{};
 int u,v,k,r0,p0,d[12];
 bool zero;
 set<Code> retained;
 I probes=0,squares=0,legal=0;
 bool read(){
    int num;if(!(cin>>id))return false;
    cin>>num>>col>>T>>b>>h>>E>>r>>p;require(bool(cin));
    require(h%3==0&&E*37==r*r+p*p-r*p+18*T);
    s[0]=r;s[1]=p;s[2]=0;return true;
 }
 void test(){
    int q=0,z=0;
    for(int j=0;j<37;j++){
       int a=D[j],b=B[j];q+=b;
       if(max({abs(b),abs(a),abs(b-a)})>3)return;
       z+=a*a+b*b-a*b;
       if(D[j]!=D[(j*g[36/h%12])%37]||B[j]!=B[(j*g[36/h%12])%37])return;
    }
    if(q!=p0||z!=E)return;
    ++legal;
    int orientation=0;
    for(int l=1;l<=36;l++){
       int x=0,y=0;
       for(int j=0;j<37;j++){
          int t=modtab[j][l];
          x+=D[j]*D[t]+B[j]*B[t]-B[j]*D[t];
          y+=D[j]*B[t]-B[j]*D[t];
       }
       if(y)return;
       int e=2*x-2*E+T;
       if(h6[l]%2)e=-e;
       if(abs(e)!=b||(l>1&&e!=orientation))return;
       orientation=e;
    }
    Code out{};bool first=true;
    for(int j=0;j<12;j++){
       Code z{};
       for(int l=0;l<13;l++){
          int q=l==12?0:g[(l+j)%12],a[3];
          a[u]=D[q];a[v]=B[q];a[k]=0;
          z[2*l]=a[0]-a[2];z[2*l+1]=a[1]-a[2];
       }
       if(first||z<out){out=z;first=false;}
    }
    retained.insert(out);
 }
 void root(Dig a,int w){
    ++squares;
    // In ordinary order restore B from 2B=D+w*aD, including the sum.
    int sum=0;
    for(int j=0;j<13;j++){
       int q=j==12?0:g[j];
       int t=D[q];for(int i=1;i<37;i++)t+=w*a[h6[i]]*D[(37+q-i)%37];
       B[q]=md(7*t);sum+=(q?3:1)*B[q];
    }
    int offset=md((p0-sum)*6); // 6*37=1 mod 13
    for(int j=0;j<13;j++){
       int q=j==12?0:g[j];int y=small(B[q]+offset);
       if(abs(y)>3||abs(D[q]-y)>3)return;
       B[q]=y;
    }
    for(int j=1;j<37;j++)B[j]=B[g[h3[j]]];
    test();
 }
 void complete(){
    ++probes;
    if(zero){
        for(int j=1;j<37;j++)B[j]=d[h3[j]];
        test();return;
    }
    for(int j=1;j<37;j++)D[j]=d[h3[j]];
    bool nz=false;int t=D[0]*D[0];for(int j=0;j<12;j++){t+=3*d[j]*d[j];nz|=d[j]!=D[0];}
    if(!nz)return;
    Dig ac{};
    for(int j=0;j<6;j++){
        int a=-t;for(int q=0;q<37;q++)a+=D[q]*D[modtab[q][g[j]]];
        ac[j]=md(a);
    }
    int l=logtable[idx(ac)];require(l>=0);
    for(int j=0;j<2;j++){
        Dig q{};
        if(logs[j]>=0)q=powers[(logs[j]+order-l)%order];
        for(auto& a:q)a=(a+3)%13;
        int v=logtable[idx(q)];
        if(v==-1)root(Dig{},1);
        else if(!(v&1)){
           root(powers[v/2],1);root(powers[v/2],-1);
        }
    }
 }
 void gen(int j,int sum,int rem){
    if(rem<0||sum*sum>rem*(12-j))return;
    if(j==12){
       if(zero&&rem!=0)return;
       for(int k=1;k<12;k++)for(int i=0;i<12;i++){
          if(d[i]<d[(i+k)%12])break;
          if(d[i]>d[(i+k)%12])return;
       }
       complete();return;
    }
    if(j>=36/h){d[j]=d[j-36/h];gen(j+1,sum-d[j],rem-d[j]*d[j]);return;}
    for(int c=j?d[0]:-3;c<=3;c++){
       d[j]=c;gen(j+1,sum-c,rem-c*c);
    }
 }
 void run(){
    for(int o=0;o<2;o++){
       Dig z{};for(int j=0;j<6;j++)z[j]=md(-2*T+((j+o)%2?-2*b:2*b));
       logs[o]=logtable[idx(z)];
    }
    for(u=0;u<3;u++)for(k=u+1;k<3;k++){
       v=3-u-k;r0=s[u]-s[k];p0=s[v]-s[k];
       zero=false;
       for(int c=-3;c<=3;c++)if((r0-c)%3==0&&3*c*c<=2*E){
          D[0]=c;gen(0,(r0-c)/3,(2*E/3-c*c)/3);
       }
       if(r0==0){
          zero=true;D.fill(0);
          for(int c=-3;c<=3;c++)if((p0-c)%3==0&&E>=c*c&&(E-c*c)%3==0){
             B[0]=c;gen(0,(p0-c)/3,(E-c*c)/3);
          }
       }
    }
    for(auto& a:retained){
       cout<<"hit "<<id<<" "<<col;for(int z:a)cout<<" "<<z;cout<<'\n';
    }
    cout<<"done "<<id<<" "<<col<<" "<<probes<<" "<<squares<<" "<<legal<<" "<<retained.size()<<endl;
 }
};
int main(){
 start();for(;;){Audit a;if(!a.read())break;a.run();}
}
