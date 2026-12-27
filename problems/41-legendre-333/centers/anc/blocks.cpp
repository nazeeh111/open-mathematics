// Count successes across all three remaining families of lags (r,d)
// with r = 1,2,4. Track the cases satisfying the nonunit lags separately.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
constexpr int p=37, n=p*p, m=3*p;
using Word=array<array<int,p>,9>;
using Shifts=array<int,3>;
using Line=array<short,n>;
using Scores=array<Line,m>;
static Scores a,b;
static unsigned char countgood[n][n];
static int which[p];
int md(int t){return (t+74)%37;}
void compute(Scores& acc){
 Word w;
 for(auto& x:w){
    int k;cin>>k;assert(cin&&k>=0&&k<8192);
    for(int j=0;j<p;++j)x[j]=2*(k>>which[j]&1)-1;
 }
 int z=0;
 for(int r:{1,2,4}){
    int g[3][p]{};
    for(int i=0;i<9;++i)for(int j=0;j<p;++j)for(int h=0;h<p;++h)
       g[i%3][md(h-j)]+=w[i][j]*w[(i+r)%9][h];
    for(int t=0;t<n;++t){
       Shifts o={0,t%37,t/37};
       for(int d=0;d<p;++d){
          int s=0;
          for(int h=0;h<3;++h)s+=g[h][md(d+o[h]-o[(r+h)%3])];
          assert(-333<=s&&s<=333);
          acc[z+d][t]=s;
       }
    }
    z+=p;
 }
}
void score(int id){
 compute(a);compute(b);
 for(auto& r:countgood)fill(r,r+n,0);
 // Use integer keys and retain every matching second index.
 for(int j=0;j<m;++j){
    int head[671],link[n];fill(head,head+671,-1);
    for(int i=0;i<n;++i){
       int u=335+b[j][i];link[i]=head[u];head[u]=i;
    }
    for(int i=0;i<n;++i){
       int v=333-a[j][i];
       for(int k=head[v];k>=0;k=link[k])++countgood[i][k];
    }
 }
 int units=0,best=-1,first=-1,second=-1,mult=0,axis=0,proper=0,minnon=333;
 int hist[m+1]{};
 for(int i=0;i<n;++i)for(int k=0;k<n;++k){
    int u=countgood[i][k];++hist[u];
    if(u>best){best=u;first=i;second=k;mult=1;}
    else if(u==best)++mult;
    if(a[0][i]+b[0][k]!=-2||a[p][i]+b[p][k]!=-2||a[2*p][i]+b[2*p][k]!=-2)continue;
    ++axis;minnon=min(minnon,2*(m-u));
    bool ok=true;
    for(int d=1;d<p;++d){
       int v=a[d][i]+b[d][k]+a[2*p+d][i]+b[2*p+d][k]+a[2*p-d][i]+b[2*p-d][k];
       if(v!=-6){ok=false;break;}
    }
    if(ok)++proper;
    if(u==m)++units;
 }
 cout<<"block "<<id<<' '<<2*(m-best)<<' '<<first<<' '<<second<<' '<<mult<<' '<<axis<<' '<<minnon<<' '<<proper<<' '<<units;
 for(int j=0;j<=best;++j)cout<<' '<<hist[j];
 cout<<endl;
}
int main(){
 which[0]=12;
 for(int i=0,x=1;i<36;++i,x=2*x%37)which[x]=i%12;
 int j;
 while(cin>>j)score(j);
 assert(cin.eof());
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
