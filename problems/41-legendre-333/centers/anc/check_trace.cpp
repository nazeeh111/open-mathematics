// Independent center search. Positions of rows 0 and 1 are relative
// to row 2. Use trits 0,2,4 on the left and 1,3,5 on the right.
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std;
using U=uint64_t;
using V=array<int,37>;
struct Item{int a,b;U h;V s,f;};
using Word=array<int,6>;
vector<Item> values[6];
int base[6][3][37];
int d[13];
constexpr int M=1024;
U goal;
int md(int u){return (u+111)%37;}
void init(){
 int exp[37]={};exp[0]=12;
 for(int i=0,u=1;i<36;i++,u=2*u%37){
    exp[u]=i%12;
    if(i<12)d[1+i]=u;
 }
 for(int k=0;k<13;++k)goal=1009*goal-6;
 for(int i=0;i<18;++i){
    int a;int read=scanf("%d",&a);assert(read==1);
    for(int j=0;j<37;++j)base[i/9*3+i%3][i%9/3][j]=2*(a>>exp[j]&1)-1;
 }
 for(int i=0;i<6;++i){
   for(int p=0;p<37;p++)for(int q=0;q<37;q++){
      int n=p+37*q;
      if(n>md(10*p)+37*md(10*q)||n>md(26*p)+37*md(26*q))continue;
      Item x{};x.a=p;x.b=q;
      int a[3]={p,q,0};
      for(int t=0;t<3;++t){
         int r=(t+1)%3;
         for(int j=0;j<37;++j)for(int y=0;y<37;++y)
            x.f[md((y+a[r])-(j+a[t]))]+=base[i][t][j]*base[i][r][y];
      }
      for(int u=0;u<37;++u)x.s[u]=x.f[u]+x.f[md(10*u)]+x.f[md(26*u)];
      for(int v:d)x.h=x.h*1009+x.s[v];
      values[i].push_back(x);
   }
   assert(values[i].size()==457);
 }
}
int traces,restored,hits;
void final_test(const Word& w,Word& mul,int i){
 if(i<6){
    for(int u:{1,10,26}){
       mul[i]=u;final_test(w,mul,i+1);if(!w[i])return;
    }
    return;
 }
 ++restored;
 for(int v=0;v<37;++v){
    int a=0;
    for(int h=0;h<6;++h)a+=values[h][w[h]].f[md(v*mul[h])];
    if(a!=-2)return;
 }
 ++hits;
 printf("lift");
 for(int i=0;i<6;++i){
    const auto& x=values[i][w[i]];int u=mul[i]*mul[i]%37;
    printf(" %d %d",md(md(x.b-x.a)*u),md(-md(u*x.b)));
 }
 puts("");
}
void test(Word w){
 for(int v:d){
    int a=0;
    for(int i=0;i<6;++i)a+=values[i][w[i]].s[v];
    if(a!=-6)return;
 }
 ++traces;Word mul{};final_test(w,mul,0);
}
struct Pair{U h;int i,j;};
vector<Pair> buckets[2][M];
struct Record{U h;int next,i,j,k;};
int main(){
 init();
 for(int e=0;e<2;++e)for(int i=0;i<457;++i)for(int j=0;j<457;++j){
    U h=values[e][i].h+values[2+e][j].h;
    if(e)h=goal-h;
    buckets[e][h%M].push_back({h,i,j});
 }
 U cnt[2]={};int hits64=0;
 vector<int> head(1<<18);
 vector<Record> db;
 for(int t=0;t<M;t+=4){
    fill(head.begin(),head.end(),-1);db.clear();
    for(int e=0;e<2;++e)for(int k=0;k<457;++k){
       U c=values[4+e][k].h;
       if(e)c=0-c;
       for(int low=0;low<4;++low){
          auto& v=buckets[e][(t+low-c)%M];cnt[e]+=v.size();
          for(auto& x:v){
             U key=x.h+c;
             int& u=head[(key>>23)&((1<<18)-1)];
             if(e==0){db.push_back({key,u,x.i,x.j,k});u=int(db.size())-1;}
             else for(int j=u;j>=0;j=db[j].next){
                const auto& p=db[j];
                if(p.h==key){++hits64;test({p.i,x.i,p.j,x.j,p.k,k});}
             }
          }
       }
    }
 }
 assert(cnt[0]==95443993&&cnt[0]==cnt[1]);
 printf("trace 95443993 95443993 %d %d %d %d\n",hits64,traces,restored,hits);
 fprintf(stderr,"cpu %g\n",double(clock())/CLOCKS_PER_SEC);
}
