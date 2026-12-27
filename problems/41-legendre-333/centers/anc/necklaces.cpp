// Independently test all translations, represented by their binary necklaces.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
using namespace std;
using U=uint64_t;
int weight,cm[19][19];
U n=0;
U totals[2][19]{},fixedRows[2]{},examples[2][19]{};
int lag(U x,int t){return __builtin_popcountll(x&((x>>t)|(x<<(37-t))));}
int centered(U x,int h){
 int s=0;for(int i=0;i<37;++i)if(x>>i&1)s+=i;
 int k=0;while(k*weight%37!=s%37)++k;
 assert(k<37);
 for(int i=0;i<37;++i)if((x>>((k+i)%37)^x>>((k+i*h)%37))&1)return 0;
 return 1;
}
constexpr int trip[6][3]={{1,10,11},{2,17,15},{3,7,4},{5,13,18},{6,14,8},{9,16,12}};
constexpr int quad[9][2]={{1,6},{2,12},{3,18},{4,13},{5,7},{8,11},{9,17},{10,14},{15,16}};
int g3(U x){
 int g=0;
 for(auto& r:trip){
   int a=lag(x,r[0]);
   g=cm[g][abs(a-lag(x,r[1]))];if(g==1)break;
   g=cm[g][abs(a-lag(x,r[2]))];if(g==1)break;
 }
 return g;
}
int g4(U x){
 int g=0;
 for(auto& r:quad){
    g=cm[g][abs(lag(x,r[0])-lag(x,r[1]))];
    if(g==1)break;
 }
 return g;
}
void visit(U x){
 ++n;
 int a=g3(x),b=g4(x);
 ++totals[0][a];++totals[1][b];
 if(!a)fixedRows[0]+=centered(x,10);
 if(!b)fixedRows[1]+=centered(x,6);
 if(a>=3&&!examples[0][a])examples[0][a]=x;
 if(b>=3&&!examples[1][b])examples[1][b]=x;
}
void rec(U x,int j,int d,int z){
 if(z<0||z>37-j)return;
 if(j==37){
    if(d==37)visit(x);
    return;
 }
 int a=x>>(j-d)&1;
 rec(x|(U(a)<<j),j+1,d,z-a);
 if(!a)rec(x|(U(1)<<j),j+1,j+1,z-1);
}
int contrast(int d){int v=d%37;return min(v,37-v);}
int main(int argc,char**argv){
 assert(argc==2);weight=atoi(argv[1]);assert(1<=weight&&weight<=18);
 for(int i=0;i<=18;++i)for(int j=0;j<=18;++j)cm[i][j]=gcd(i,j);
 int s=0,t=0;
 for(auto& r:trip){
    int a=contrast(10*r[0]),b=contrast(26*r[0]);
    assert((r[1]==a&&r[2]==b)||(r[1]==b&&r[2]==a));
    for(int j:r)s|=1<<(j-1);
 }
 for(auto& r:quad){
    assert(r[1]==contrast(6*r[0]));for(int j:r)t|=1<<(j-1);
 }
 assert(s==t&&s==262143);
 U choose=1;
 for(int j=1;j<=weight;++j)choose=choose*(38-j)/j;
 rec(0,1,1,weight);
 assert(37*n==choose);
 for(int j=0;j<2;++j){
    cout<<"count "<<weight<<' '<<j+3<<' '<<n<<' '<<fixedRows[j];
    U z=0;for(U a:totals[j]){cout<<' '<<a;z+=a;}
    cout<<"\n";assert(z==n);
    for(int i=3;i<=18;++i)if(examples[j][i])cout<<"example "<<weight<<' '<<j+3<<' '<<i<<' '<<examples[j][i]<<"\n";
 }
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
