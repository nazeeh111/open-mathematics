#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint64_t;
using Row=array<int,13>;
using C=array<int,3>;
using Whole=array<int,111>;
static int cosine[333],cls[37],rep[12];
static void need(bool b){if(!b){cerr<<"bad\n";exit(2);}}
struct Term{C w;int n;int amp[12];};
static vector<Term> opts[6][10];
static int basic[12];
static void init(){
 int n;need(bool(cin>>n)&&n==25846028);for(int& x:cosine)need(bool(cin>>x));
 cls[0]=12;
 for(int i=0,j=1;i<36;i++,j=j*2%37){cls[j]=i%12;if(i<12)rep[i]=j;}
 for(int j=0;j<6;j++){
    for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)for(int c=-3;c<=3;c+=2){
        Term e{};e.w={a,b,c};e.n=(abs(a)==3)+(abs(b)==3)+(abs(c)==3);
        for(int h=0;h<12;h++){
            for(int l=0;l<3;l++){
                for(int t=1;t<37;t++)if(cls[t]==j){
                    int phase=(111*l+9*rep[h]*t)%333;
                    e.amp[h]+=e.w[l]*(cosine[(111+phase)%333]-cosine[(444-phase)%333]);
                }
            }
        }
        opts[j][(a+b+c+9)/2].push_back(e);
    }
 }
 for(int h=0;h<12;h++)basic[h]=cosine[111]-cosine[222]+cosine[0];
}
struct Input{
 int ord;
 Row x,y;
 int gap[7][2]{};
 C w[6];
 U tried[2][10]{},pass[2][10]{};
 bool read(int i){
    ord=i;if(!(cin>>x[0]))return false;
    for(int j=1;j<13;j++)need(bool(cin>>x[j]));
    need(x[12]==1);
    for(int h=5;h>=0;h--){
       need(x[h]==-x[h+6]);
       int a=10,b=-10;
       for(auto& t:opts[h][(x[h]+9)/2]){
          a=min(a,t.w[1]-t.w[2]);b=max(b,t.w[1]-t.w[2]);
       }
       gap[h][0]=gap[h+1][0]+a;gap[h][1]=gap[h+1][1]+b;
    }
    return true;
 }
 void visit(int j,int s,int n,const int* old){
    if(n>9||s+gap[j][0]>4||s+gap[j][1]<2)return;
    if(j==6){
       need(s==2||s==4);int t=s/2-1;
       ++tried[t][n];
       for(int i=0;i<12;i++)if(abs(2*old[i]+1000000)>44733500)return;
       ++pass[t][n];emit(t,n);return;
    }
    for(auto& l:opts[j][(x[j]+9)/2]){
       w[j]=l.w;
       int z[12];for(int k=0;k<12;k++)z[k]=old[k]+l.amp[k];
       visit(j+1,s+l.w[1]-l.w[2],n+l.n,z);
    }
 }
 void emit(int t,int k){
    U v=0;
    for(auto a:w)for(int r:a)v=(v<<2)+((r+3)>>1);
    cout<<ord<<" "<<t<<" "<<k<<" "<<v<<"\n";
 }
 void run(){
    visit(0,0,0,basic);
    for(int i=0;i<2;i++)for(int k=0;k<=9;k++)if(tried[i][k])
        cerr<<ord<<" "<<i<<" "<<k<<" "<<tried[i][k]<<" "<<pass[i][k]<<"\n";
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 for(int i=0;;i++){
    Input v;
    if(!v.read(i)){need(i==219);break;}
    v.run();
 }
}
