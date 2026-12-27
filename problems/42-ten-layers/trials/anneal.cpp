// Experimental search. All accepted results require a separate all-input check.
// Build with c++ -O3 -std=c++17. The Python entry point prepares the data.
#ifdef NDEBUG
#error "The checkpoint reader and consistency checks require assertions"
#endif
#include <cstdio>
#include <cstdlib>
#include <tuple>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
namespace orbit{
constexpr int M=18,D=11;
using U=uint64_t;
using Int=int64_t;
int n,d,N;
inline int bit(int i){return 1<<i;}
inline int pc(U w){return __builtin_popcountll(w);}
int ideal[M+1];
int target(int y){return ideal[n-pc(y)];}
static U engine;
U rng(){engine^=engine<<13;engine^=engine>>7;engine^=engine<<17;return engine;}
int pick(int m){assert(m>0);return (rng()>>17)%m;}
double unit(){return (rng()>>11)*0x1.0p-53;}
struct Gate{int a=0,b=0;};
struct Row{
 signed char x[M];
 void init(){iota(x,x+M,0);}
 bool free(int a)const{return x[a]==a;}
 int erase(int i){int j=x[i];x[j]=j;x[i]=i;return j;}
 void pair(int a,int b){
  assert(0<=a&&a<n&&0<=b&&b<n&&a!=b&&free(a)&&free(b));
  x[a]=b;x[b]=a;
 }
 void verify()const{for(int i=0;i<n;i++)assert(x[i]>=0&&x[i]<n&&x[x[i]]==i);}
 int play(int y)const{
  for(int i=0;i<n;i++){int j=x[i];if(j>i&&(y&bit(i))&&!(y&bit(j)))y^=bit(i)|bit(j);}
  return y;
 }
 void emit(ostream&f)const{
   bool empty=true;for(int i=0;i<n;i++)if(x[i]>i){
     if(!empty)f<<' ';
     empty=false;f<<i+1<<','<<int(x[i])+1;
   }
   f<<'\n';
 }
};
struct Net{
 Row row[D];
 void init(){for(auto&a:row)a.init();}
 int play(int y,int dep=-1)const{
   for(int t=0;t<(dep<0?d:dep);t++)y=row[t].play(y);return y;
 }
 void emit(ostream&f)const{for(int t=0;t<d;t++)row[t].emit(f);}
 void save(const string&path)const{
    string p=path+".new";ofstream f(p);assert(f);emit(f);f.close();assert(f);
    assert(!rename(p.c_str(),path.c_str()));
 }
 string encode()const{string s;for(int t=0;t<d;t++)for(int i=0;i<n;i++)s+=char('A'+row[t].x[i]);return s;}
 void decode(const string&s){
   init();assert(int(s.size())==d*n);
   for(int t=0;t<d;t++){
    for(int i=0;i<n;i++)row[t].x[i]=s[t*n+i]-'A';
    row[t].verify();
   }
 }
 void load(istream&f){
    string line;init();
    for(int t=0;t<d;t++){
     assert(bool(getline(f,line)));
     istringstream ss(line);int a,b;char c;
     while(ss>>a){assert(bool(ss>>c>>b)&&c==','&&1<=a&&a<b&&b<=n);row[t].pair(a-1,b-1);}
     assert(ss.eof());row[t].verify();
    }
 }
 int exact()const{
   int loss=0;for(int x=0;x<N;x++)loss+=play(x)!=target(x);
   return loss;
 }
};

void setup(int width,int dep,U seed){
  n=width;d=dep;N=bit(n);engine=seed;
  assert(n>=3&&n<=M&&d>=3&&d<=D);
  for(int i=0;i<=n;i++)ideal[i]=N-bit(i);
}
using W=vector<int>;

using Edges=array<int,M>;
using Trace=array<int,D+1>;
int top(int x){return 31-__builtin_clz(x);}
int low(int x){return __builtin_ctz(x);}
long ms(){return long(clock()*1000./CLOCKS_PER_SEC);}
int pairsOf(int i,int j){return bit(i)|bit(j);}
int interval(int i,int j){return bit(j)-bit(i);}

constexpr int K=7;
int m;
struct ArcD {
    int p,q,x,y;
    bool join;
};
struct Form {
    int due[3]{},last=0;
    bool operator<(const Form&b)const{
        return tie(due[0],due[1],due[2],last)<tie(b.due[0],b.due[1],b.due[2],b.last);
    }
};
struct Router{
    vector<ArcD> edge[M];
    int sz[M+1]{};
    int record[M][512]{};
    int work[M+1][512]{};
    int weight[M][K]{},savings[M][K][K]{};
    void init(){
       map<Form,int> curr,next;
       curr[Form{}]=0;
       for(int t=0;t<n;t++){
           edge[t].clear();next.clear();sz[t]=curr.size();
           for(auto [key,x]:curr){
              int occupied=key.due[0];
              for(int j=occupied?occupied-1:t;j<min(n,t+4);j++){
                 if(occupied&&j+1!=occupied)break;
                 if(j>t&&j<t+3&&key.due[j-t])continue;
                 int pos=j-t+3;
                 Form z;
                 z.due[0]=key.due[1];z.due[1]=key.due[2];
                 if(j>t)z.due[j-t-1]=t+1;
                 for(int join=0;join<=int(key.last>0);join++){
                     z.last=join?0:pos+1;
                     auto it=next.emplace(z,int(next.size())).first;
                     edge[t].push_back({x,it->second,pos,key.last-1,bool(join)});
                 }
              }
           }
           curr.swap(next);assert(curr.size()<512);
       }
       sz[n]=curr.size();
    }
    int finish(Row&prev,Row&last){
       work[0][0]=0;
       for(int t=0;t<n;t++){
          fill(work[t+1],work[t+1]+sz[t+1],1<<29);
          for(int k=0;k<int(edge[t].size());k++){
             const auto&a=edge[t][k];
             int cost=work[t][a.p]+weight[t][a.x];
             if(a.join)cost-=savings[t][a.y][a.x];
             if(cost<work[t+1][a.q]){work[t+1][a.q]=cost;record[t][a.q]=k;}
          }
       }
       int p=min_element(work[n],work[n]+sz[n])-work[n],cost=work[n][p];
       prev.init();last.init();
       for(int i=n-1;i>=0;i--){
          auto&a=edge[i][record[i][p]];
          if(a.join)last.pair(i-1,i);
          int j=i+a.x-3;if(i<j)prev.pair(i,j);
          p=a.p;
       }
       assert(p==0&&cost>=0);return cost;
    }
} dp;
struct Task{int a,b,goal;};
struct Block{
    U start[M]{},target[M]{},critical[M]{};
};
struct Sample{
   vector<Block> words;
   vector<int> key;
   void pack(const vector<Task>&tasks,const W&subset){
      key=subset;words.clear();words.resize((key.size()+63)/64);
      int t=0;
      for(int k:key){
         const auto&v=tasks[k];auto &z=words[t>>6];U bitpos=U(1)<<(t&63);++t;
         for(int j=0;j<m;j++){
           if(v.a&bit(j))z.start[j]|=bitpos;
           if(!(v.b&bit(j)))z.start[m+j]|=bitpos;
         }
         for(int j=0;j<n;j++)if(v.goal&bit(j))z.target[j]|=bitpos;
         int zeros=n-pc(v.goal);if(zeros<n)z.critical[zeros]|=bitpos;
      }
   }
};
struct Data{
   vector<Task> universe;
   W all,pure;
   Sample wide;
   int digit[512][512]{};
   void reset(int width,int depth,U seed){
       setup(width,depth,seed);m=n/2;assert(2*m==n);dp.init();
       universe.clear();pure.clear();all.clear();
       for(int a=0;a<bit(m);a++){
           int b0=bit(m)-1-a;
           for(int b=b0;;b=(b-1)&b0){
               int k=universe.size();all.push_back(k);digit[a][b]=k;
               if(!a||!b)pure.push_back(k);
               universe.push_back({a,b,ideal[m-pc(a)+pc(b)]});
               if(!b)break;
           }
       }
       wide.pack(universe,all);
   }
   int scalar(const Net&q,int k,int h,int metric=1)const{
       const auto&r=universe[k];
       int w=r.a;
       for(int i=0;i<m;i++)if(!(r.b&bit(i)))w|=bit(q.row[0].x[i]);
       for(int t=1;t<d;t++)w=q.row[t].play(w);
       if(!metric)return w!=r.goal;
       int loss=h*pc(w&~r.goal);
       for(int i=0;i<n;i++)loss+=i*(((r.goal>>i)&1)-((w>>i)&1));
       return loss;
   }
} dataSet;
void frame(const Net&q,const Block&b,int upto,U*x){
    for(int i=0;i<m;i++){x[i]=b.start[i];x[q.row[0].x[i]]=b.start[m+i];}
    for(int t=1;t<upto;t++)for(int i=0;i<n;i++){
        int j=q.row[t].x[i];
        if(j>i){U u=x[i],v=x[j];x[i]=u&v;x[j]=u|v;}
    }
}
int ending(Net&q,const Sample&batch,int price){
    int gain[M]{},cost=0;
    for(auto&b:batch.words){
        U x[M];frame(q,b,d-1,x);
        for(int i=0;i<n;i++){
            cost+=price*pc(x[i]&~b.target[i])+i*(pc(b.target[i])-pc(x[i]));
            if(i){U swap=x[i-1]&~x[i];gain[i]+=price*pc(swap&b.critical[i])+pc(swap);}
        }
    }
    int best[M+1]{};
    for(int i=1;i<n;i++)best[i+1]=max(best[i],best[i-1]+gain[i]);
    auto &out=q.row[d-1];out.init();
    for(int i=n-1;i>0;)if(best[i+1]>best[i]){out.pair(i-1,i);i-=2;}else --i;
    assert(cost>=best[n]);
    return cost-best[n];
}
int pairOpt(Net&q,const Sample&batch,int price){
    for(int i=0;i<n;i++)for(int k=0;k<K;k++){
       dp.weight[i][k]=0;
       fill(dp.savings[i][k],dp.savings[i][k]+K,0);
    }
    for(auto&b:batch.words){
        U x[M],z[M][K];
        frame(q,b,d-2,x);
        for(int i=0;i<n;i++)for(int j=max(0,i-3);j<=min(n-1,i+3);j++){
            int a=j-i+3;
            U y=z[i][a]=i<j?(x[i]&x[j]):(x[i]|x[j]);
            dp.weight[i][a]+=price*pc(y&~b.target[i])+i*(pc(b.target[i])-pc(y));
            if(i)for(int k=max(0,i-4);k<=min(n-1,i+2);k++){
               int r=k-i+4;
               U w=z[i-1][r]&~y;
               dp.savings[i][r][a]+=price*pc(w&b.critical[i])+pc(w);
            }
        }
    }
    return dp.finish(q.row[d-2],q.row[d-1]);
}
struct Rating {
    int bad=0,total=0,pure=0,deep=0;
    bool operator<(const Rating&b)const{
        return tie(total,bad,pure,deep)<tie(b.total,b.bad,b.pure,b.deep);
    }
    bool operator==(const Rating&b)const{
        return tie(total,bad,pure,deep)==tie(b.total,b.bad,b.pure,b.deep);
    }
};
Rating exact(const Net&q,W*archive=nullptr){
   int begin=0;Rating z;
   if(archive)archive->clear();
   for(auto&b:dataSet.wide.words){
      U x[M],error=0;frame(q,b,d,x);
      for(int i=0;i<n;i++){
         error|=x[i]^b.target[i];
         z.total+=pc(x[i]&~b.target[i]);
         z.deep+=i*(pc(b.target[i])-pc(x[i]));
      }
      z.bad+=pc(error);
      for(U w=error;w;w&=w-1){
         int k=begin+__builtin_ctzll(w);
         if(archive)archive->push_back(k);
         auto&t=dataSet.universe[k];z.pure+=!t.a||!t.b;
      }
      begin+=64;
   }
   return z;
}

void randomFirst(Row&r,bool involution){
    int a[M];
    iota(a,a+m,0);
    for(int i=1;i<m;i++)swap(a[i],a[pick(i+1)]);
    r.init();
    if(involution){
       int c=2*pick(m/2+1);
       for(int k=0;k<c;k+=2){
          r.pair(a[k],n-1-a[k+1]);r.pair(a[k+1],n-1-a[k]);
       }
       for(int k=c;k<m;k++)r.pair(a[k],n-1-a[k]);
    }else for(int i=0;i<m;i++)r.pair(i,n-1-a[i]);
}
void fillRow(Row&r,int t,bool mirror,int factor){
   int a[M],k=0;
   for(int i=0;i<(mirror?m:n);i++)if(r.free(i))a[k++]=i;
   int reach=min(n-1,bit(d-t)-1);
   if(t>2&&pick(4))reach=min(reach,max(2,d-t));
   while(k>0){
      int j=pick(k),x=a[j];
      a[j]=a[--k];
      int y=x,best=-1,pos=-1;
      for(int p=0;p<k;p++){
         int z=a[p];
         bool cross=mirror&&pick(100)<factor;
         if(cross)z=n-1-z;
         if(abs(z-x)>reach){
            if(cross&&abs(a[p]-x)<=reach)z=a[p];else continue;
         }
         int score=pick(88);
         if(score>best)best=score,y=z,pos=p;
      }
      if(pos<0){
         if(mirror&&abs(n-1-2*x)<=reach&&pick(5))r.pair(x,n-1-x);
         continue;
      }
      if(t>=3&&!pick(10))continue;
      a[pos]=a[--k];r.pair(x,y);
      if(mirror)r.pair(n-1-x,n-1-y);
   }
}
vector<string> catalogue;
void randomize(Net&z,int path,int variety){
    z.init();randomFirst(z.row[0],pick(2));
    if(!catalogue.empty()&&path){
       string a=catalogue[pick(catalogue.size())];
       string b=pick(3)?a:catalogue[pick(catalogue.size())];
       for(int t=1;t<d-2;t++){
          for(int i=0;i<m;i++){
             int x=a[(t-1)*m+i]-48,y=b[(t-1)*m+i]-48;
             if(i<x)z.row[t].pair(i,x);
             if(i<y)z.row[t].pair(n-1-i,n-1-y);
          }
          W L,H;
          for(int i=0;i<m;i++){
             if(z.row[t].free(i))L.push_back(i);
             if(z.row[t].free(n-1-i))H.push_back(n-1-i);
          }
          while(!L.empty()&&!H.empty()){
             int p=pick(L.size()),q=pick(H.size());
             int x=L[p],y=H[q];
             if(y-x<bit(d-t)&&pick(5))z.row[t].pair(x,y);
             L[p]=L.back();L.pop_back();H[q]=H.back();H.pop_back();
          }
       }
    }else{
       for(int t=1;t<d-2;t++)fillRow(z.row[t],t,true,variety);
    }
}
bool mirrored(const Row&r){
    for(int i=0;i<m;i++)if(r.x[n-1-i]!=n-1-r.x[i])return false;
    return true;
}
void swapBoundary(Net&q,int t,int x,int y,bool reflect){
    int map[M];iota(map,map+n,0);swap(map[x],map[y]);
    if(reflect&&y!=n-1-x)swap(map[n-1-x],map[n-1-y]);
    for(int k=t;k<d-1;k++){
       Row r=q.row[k];q.row[k].init();
       for(int i=0;i<n;i++){
          int j=r.x[i];if(i>=j)continue;
          int a=map[i],b=map[j];
          q.row[k].pair(a,b);
          if(a>b)swap(map[i],map[j]);
       }
    }
}
void tieGate(Row&r,int x,int y,bool fill){
    if(x==y)return;
    int a=r.erase(x),b=r.erase(y);
    if(a==y)return;
    r.pair(x,y);
    if(fill&&a!=x&&b!=y)r.pair(a,b);
}
void mirrorGate(Row&r,int x,int y){
    // Replace the local matching on the affected pairs of reflected ports.
    int v[8],c=0;
    for(int i:{x,y,n-1-x,n-1-y})if(!r.free(i)){
       int j=r.erase(i);v[c++]=i;v[c++]=j;
    }
    r.pair(x,y);if(x+y!=n-1)r.pair(n-1-x,n-1-y);
    int pending=-1;
    for(int k=0;k<c;k++){
       int a=v[k];
       if(!r.free(a)||a>=m)continue;
       if(!pick(7))continue;
       if(pending<0){pending=a;continue;}
       if(!pick(4))a=n-1-a;
       r.pair(a,pending);r.pair(n-1-a,n-1-pending);pending=-1;
    }
    if(pending>=0&&!r.free(pending))abort();
    if(pending>=0&&pick(3))r.pair(pending,n-1-pending);
    assert(mirrored(r));
}
void move(Net&q,int sym,bool deep=false){
    int kind=pick(100);
    if(kind<14){
       Row&r=q.row[0];int x=pick(m),y=(x+1+pick(m-1))%m;
       int a=r.erase(x),b=r.erase(y);r.pair(a,y);r.pair(b,x);return;
    }
    int t=1+pick(d-3);
    if(!pick(6))t=1+pick(min(3,d-3));
    Row&r=q.row[t];bool mirror=(t<=sym||(!pick(6)&&mirrored(r)));
    int x=pick(n),y;
    int span=min(n-1,bit(d-t)-1);
    if(t>2&&pick(3))span=min(span,d-t);
    do{int a=max(0,x-span);y=a+pick(1+min(n-1,x+span)-a);}while(y==x);
    if(kind<=32||deep){
        int k=x;
        if(!pick(3)&&m>=4){x=pick(m);y=(x+1+pick(m-1))%m;}
        (void)k;
        swapBoundary(q,t,x,y,mirror);return;
    }
    if(kind<=38){
        r.init();fillRow(r,t,mirror,pick(50));return;
    }
    if(kind<=49){
        int a=1+pick(d-3),j=r.x[x];
        if(a!=t&&j!=x&&q.row[a].free(x)&&q.row[a].free(j)&&((a>sym&&t>sym)||(a<=sym&&t<=sym&&mirrored(r)&&mirrored(q.row[a])))){
           q.row[a].pair(x,j);r.erase(x);
           if(a<=sym&&j!=n-1-x){q.row[a].pair(n-1-x,n-1-j);r.erase(n-1-x);}
           return;
        }
    }
    if(kind<=54){
       if(!r.free(x)){r.erase(x);if(mirror)r.erase(n-1-x);return;}
    }
    if(mirror&&mirrored(r))mirrorGate(r,x,y);
    else tieGate(r,x,y,pick(4));
}
void mix(const Net&seed,Net&q,int sym){
    int from=1+pick(d-3),to=from+pick(d-1-from);
    for(int t=from;t<=to;t++)if(t>sym||mirrored(seed.row[t]))q.row[t]=seed.row[t];
}

struct CrossPlan{int left,right,e1,e2;};
struct Border{
   vector<CrossPlan> choices;
   int from[M+1][4]{},list[M+1][4]{};
   void start(){
      choices.clear();
      // State: low bit at the last wire, next bit penultimate free.
      for(int avail=0;avail<4;avail++)for(int len=1;len<=2;len++){
         int free=bit(len)-1;
         for(int u=-1;u<2;u++)for(int v=-1;v<2;v++){
             if((u>=0&&!(avail&1))||(v>=0&&!(avail&2))||u>=len||v>=len||(u==v&&u>=0))continue;
             int rest=free;
             if(u>=0)rest^=bit(len-1-u);if(v>=0)rest^=bit(len-1-v);
             choices.push_back({avail,4*len+rest,u,v<0?-1:2+v});
         }
      }
   }
   int sum[M+1],def[M+1],win[M+1][4],gain[M+1][4];
   void base(const Net&q,const Sample&s,bool secondary){
       fill(sum,sum+n+1,0);fill(def,def+n+1,0);
       for(int i=0;i<=n;i++)for(int j=0;j<4;j++)win[i][j]=gain[i][j]=0;
       for(auto&b:s.words){
           U v[M];frame(q,b,d-2,v);
           int weight=0;
           for(int k=1;k<n;k++){
               if(secondary){
                  weight+=pc(v[k-1])-pc(b.target[k-1]);def[k]+=weight;
               }
               U test=b.critical[k];
               if(test){
                   int h=0;
                   if(2*k<=n)for(int i=0;i<k;i++)h+=pc(v[i]&test);
                   else for(int i=k;i<n;i++)h+=pc(~v[i]&test);
                   sum[k]+=h;
               }
               if(test||secondary)for(int a=0;a<4;a++){
                  int i=k-1-a/2,j=k+a%2;if(i<0||j>=n)continue;
                  U x=v[i]&~v[j]; if(secondary)gain[k][a]+=pc(x);
                  if(test)win[k][a]+=pc(x&test);
               }
           }
       }
   }
   int call(Net&q,const Sample&s,int constant,int border,int fee){
      base(q,s,border>0);
      constexpr int big=1<<28;
      int cost[M+1][4];
      for(int i=0;i<=n;i++)for(int j=0;j<4;j++)cost[i][j]=big;
      cost[1][1]=cost[2][3]=0;from[1][1]=from[2][3]=0;
      for(int k=1;k<n;k++){
        for(int id=0;id<int(choices.size());id++){
           auto c=choices[id];int p=k+c.right/4,avail=c.right%4;
           if(p>n||cost[k][c.left]>=big)continue;
           int a=sum[k],b=def[k];
           if(c.e1>=0){a-=win[k][c.e1];b-=gain[k][c.e1];}
           if(c.e2>=0){a-=win[k][c.e2];b-=gain[k][c.e2];}
           assert(a>=0&&b>=0);
           int charge=constant*a+border*b+fee*(a!=0);
           int value=cost[k][c.left]+charge;
           if(value<cost[p][avail]){
              cost[p][avail]=value;from[p][avail]=k;list[p][avail]=id;
           }
        }
      }
      auto &prev=q.row[d-2],&out=q.row[d-1];
      prev.init();out.init();
      int end=0;for(int j=1;j<4;j++)if(cost[n][j]<cost[n][end])end=j;
      int answer=cost[n][end];assert(answer<big);
      for(int p=n;p;){
          int k=from[p][end];
          if(p-k==2)out.pair(k,k+1);
          if(k){
             auto c=choices[list[p][end]];
             if(c.e1>=0)prev.pair(k-1,k+c.e1);
             if(c.e2>=0)prev.pair(k-2,k+c.e2-2);
             end=c.left;
          }
          p=k;
      }
      return answer;
   }
} metric;
int literalLoss(const Net&q,const Sample&s,int first,int second,int fee){
    int losses[M+1]{},gaps[M+1]{};
    for(int index:s.key){
        const auto &u=dataSet.universe[index];
        int w=u.a;
        for(int i=0;i<m;i++)if(!(u.b&bit(i)))w|=bit(q.row[0].x[i]);
        for(int t=1;t<d-1;t++)w=q.row[t].play(w);
        for(int k=1;k<n;k++)if(q.row[d-1].x[k]!=k-1){
           int lag=pc(w&(bit(k)-1))-pc(u.goal&(bit(k)-1));
           assert(lag>=0);
           gaps[k]+=lag;
           if(k==n-pc(w))losses[k]+=lag;
        }
    }
    int cost=0;
    for(int k=1;k<n;k++)cost+=first*losses[k]+second*gaps[k]+fee*int(losses[k]>0);
    return cost;
}

void formBatch(Sample&s,const W&bad,int size){
    W subset;int upper=dataSet.universe.size();
    if(size>=upper){s=dataSet.wide;return;}
    subset.reserve(size);
    int quota=min({int(bad.size()),size/4,130});
    if(quota){
       int start=pick(bad.size());
       for(int t=0;t<quota;t++)subset.push_back(bad[(start+t)%bad.size()]);
    }
    int pure=min(size/12,int(dataSet.pure.size()));
    for(int i=0;i<pure;i++)subset.push_back(dataSet.pure[pick(dataSet.pure.size())]);
    while(int(subset.size())<size)subset.push_back(pick(upper));
    s.pack(dataSet.universe,subset);
}
struct Entry{
    Net q;Rating score;
};
struct Reservoir{
    vector<Entry> r;
    int length=0,accepted=0;long long steps=0,pairs=0,total=0;
    bool update(const Net&q,Rating z){
       string code=q.encode();
       int near=-1,dist=999;
       for(int k=0;k<int(r.size());k++){
          int diff=0;
          for(int t=0;t<d;t++)for(int i=0;i<n;i++)diff+=q.row[t].x[i]!=r[k].q.row[t].x[i];
          if(diff<dist)dist=diff,near=k;
       }
       if(!dist)return false;
       if(near>=0&&dist<n){
          if(!(z<r[near].score)&&(!(z==r[near].score)||pick(3)))return false;
          r.erase(r.begin()+near);
       }else if(r.size()>=88&&r.back().score<z)return false;
       auto loc=lower_bound(r.begin(),r.end(),z,[](const Entry&v,const Rating&w){return v.score<w;});
       bool best=loc==r.begin()&&(r.empty()||z<r.front().score);
       r.insert(loc,Entry{q,z});if(r.size()>88)r.pop_back();return best;
    }
    void persist(const string&label){
       auto file=label+".state";auto temp=file+".next";ofstream g(temp);
       g<<engine<<" "<<length<<" "<<accepted<<" "<<steps<<" "<<pairs<<" "<<total<<"\n";
       for(auto&q:r)g<<q.q.encode()<<"\n";
       g.close();assert(g);assert(!rename(temp.c_str(),file.c_str()));
    }
    void restore(const string&label){
       ifstream f(label+".state");if(!f)return;
       assert(bool(f>>engine>>length>>accepted>>steps>>pairs>>total));
       string line;
       while(f>>line){
          Net z;z.decode(line);
          for(int i=0;i<m;i++)assert(z.row[0].x[i]>=m);
          auto c=exact(z);
          assert(r.empty()||!(c<r.back().score));r.push_back({z,c});
       }
       assert(f.eof()&&!r.empty()&&r.size()<=88);
    }
    bool consider(Net q,const string&name,Rating z){
        ++total;
        if(!z.bad){
            assert(!z.total&&!z.pure&&!z.deep&&!q.exact());q.save(name+".winner");
            cout<<"winner "<<n<<" "<<d<<" epoch "<<length<<" steps "<<steps<<" ms "<<ms()<<endl;
            return true;
        }
        if(update(q,z)){
           q.save(name+".best");
           cout<<"improved "<<length<<" bad "<<z.bad<<" missing "<<z.total<<" pure "<<z.pure<<" travel "<<z.deep<<" states "<<r.size()<<" ms "<<ms()<<endl;
        }
        return false;
    }
};
void seedCatalogue(){
   if(n!=18||d!=10)return;
   for(string key:{"scratch","seventeen","eighteen"}){
      ifstream f("halves-"+key+".data");assert(f);string q,a,b;
      int stop=0;
      while(f>>q>>a>>b){
         assert(a.size()==81&&b.size()==81);
         catalogue.push_back(a);if(a!=b)catalogue.push_back(b);
         if(++stop>=650)break;
      }
   }
}
void spin(int w,int h,int limit,int group,int iterations,int amount,U seed,string name){
   dataSet.reset(w,h,seed);seedCatalogue();metric.start();
   Reservoir keep;keep.restore(name);
   Sample sample;W residual;
   while(keep.length<limit){
       ++keep.length;
       int sym=pick(5)?1+pick(d-3):0;
       if(!pick(5))sym=d-3;
       bool raw=keep.r.empty()||pick(5)==0;
       Net current;
       if(raw)randomize(current,pick(2),pick(40));
       else{
          current=keep.r[pick(pick(keep.r.size())+1)].q;
          if(!pick(4))mix(keep.r[pick(keep.r.size())].q,current,sym);
          if(pick(3)==0)for(int i=1+pick(8);i;i--)move(current,sym);
       }
       auto rating=exact(current,&residual);
       int base=pick(3)?9:pick(4);
       for(int phase=0;phase<group;phase++){
          formBatch(sample,residual,amount);
          // Preserve the random stream used to produce the checkpoint.
          (void)(phase&1?base:pick(16));
          int c=1+pick(10),g=pick(3)==1?1:0,fee=pick(4)?0:2+pick(19);
          int start=metric.call(current,sample,c,g,fee);++keep.pairs;
          int val=start,best=start;
          Net elite=current;
          double temp=double(c+g*3)*(raw?0.92:0.52)*(phase==0?1.48:0.73);
          double minimum=double(c+g*3)*0.06,dec=pow(minimum/temp,1./iterations);
          for(int k=0;k<iterations;k++){
              if(!val&&!pick(3))break;
              Net trial=current;
              int op=pick(16);
              if(op==1){
                  move(trial,sym,true);move(trial,sym);
              }else if(op==2){
                  move(trial,sym);move(trial,sym);
              }else move(trial,sym);
              int cost;
              cost=metric.call(trial,sample,c,g,fee);
              ++keep.steps;
              if(cost<=val||unit()<exp((val-cost)/temp)){
                 ++keep.accepted;current=trial;val=cost;
                 if(val<best||(val==best&&!pick(3))){
                    best=val;elite=current;
                 }
              }
              temp*=dec;
          }
          if(phase+1==group||!pick(2))current=elite;
          rating=exact(current,&residual);
          if(keep.consider(current,name,rating))return;
          if(phase+1==group||rating.bad<=8||!pick(9)){
              Net final=current;if(pick(3))pairOpt(final,dataSet.wide,9);else metric.call(final,dataSet.wide,12,1,100);++keep.pairs;
              auto r=exact(final);
              if(keep.consider(final,name,r))return;
              if(r<rating){current=final;rating=exact(current,&residual);}
          }
          if(phase==group/2&&!pick(2))sym=0;
          raw=false;
       }
       if(!(keep.length%20)||keep.length==1||keep.length==limit){
          keep.persist(name);
          auto v=keep.r.front().score;
          cout<<"cycle "<<keep.length<<" tokens "<<v.total<<" bad "<<v.bad<<" pure "<<v.pure<<" steps "<<keep.steps<<" opt "<<keep.pairs<<" accepted "<<keep.accepted<<" ms "<<ms()<<endl;
       }
   }
}
void enumerate(Row&r,int left,int bound,vector<Row>&out){
    if(!left){out.push_back(r);return;}
    int i=low(left);left^=bit(i);
    enumerate(r,left,bound,out);
    for(int k=left;k;k&=k-1){
        int j=low(k);if(j-i>bound)break;
        r.pair(i,j);enumerate(r,left^bit(j),bound,out);r.erase(i);
    }
}

void controls(const string&networkPath){
    int small=0,large=0,pos=0;
    metric.start();
    for(auto [w,h]:vector<pair<int,int>>{{6,5},{8,6},{10,7},{12,8},{14,9},{16,9},{18,11}}){
       dataSet.reset(w,h,1981);
       Row x;x.init();vector<Row> prev,last;
       if(n<=8){enumerate(x,N-1,3,prev);enumerate(x,N-1,1,last);}
       for(int k=0;k<24;k++){
          Net q;randomize(q,0,30);
          int c=1+pick(6),g=pick(2),fee=pick(7);
          for(int j=0;j<6;j++){move(q,d-3);for(auto&r:q.row)r.verify();}
          W tmp;exact(q,&tmp);
          Sample s;formBatch(s,tmp,89);
          int value=metric.call(q,s,c,g,fee);
          assert(literalLoss(q,s,c,g,fee)==value);
          if(!prev.empty()&&(n==6||k<3)){
             auto b=q;int best=1<<26;
             for(auto&p:prev)for(auto&t:last){
                b.row[d-2]=p;b.row[d-1]=t;
                bool legal=true;
                for(int i=0;i<n;i++)if(p.x[i]>i){
                    int j=p.x[i];
                    int l=max(i,int(t.x[i])),r=min(j,int(t.x[j]));
                    if(r-l!=1)legal=false;
                }
                if(!legal)continue;
                int score=literalLoss(b,s,c,g,fee);
                best=min(best,score);small++;
             }
             assert(value==best);
          }
          large++;
       }
       Net q;ifstream f(networkPath+"/"+to_string(w)+".txt");q.load(f);
       assert(!q.exact());
       int label[M]{};int k=0;
       for(int i=0;i<n;i++)if(int j=q.row[0].x[i];i<j){label[i]=k;label[j]=n-1-k;++k;}
       assert(k==m);Net known;known.init();
       for(int t=0;t<d;t++)for(int i=0;i<n;i++)if(int j=q.row[t].x[i];i<j){
           known.row[t].pair(label[i],label[j]);if(label[i]>label[j])swap(label[i],label[j]);
       }
       assert(!known.exact());assert(exact(known).total==0);
       for(auto [a,b,c]:vector<array<int,3>>{{1,0,0},{0,1,4},{2,1,3},{0,0,1}}){
           Net u=known;int value=metric.call(u,dataSet.wide,a,b,c);
           assert(!value&&!u.exact()&&!exact(u).bad);pos++;
       }
       cout<<"border "<<w<<" tests "<<large<<" tails "<<small<<" true "<<pos<<" ms "<<ms()<<endl;
    }
}
}
int main(int argc,char**argv){
   if(argc==2)orbit::controls(argv[1]);
   else{
      assert(argc==9&&stoi(argv[1])==18&&stoi(argv[2])==10);
      assert(stoi(argv[3])>=1&&stoi(argv[4])>=1&&stoi(argv[5])>=1);
      assert(stoi(argv[6])>=32&&stoi(argv[6])<=19683&&stoull(argv[7]));
      orbit::spin(stoi(argv[1]),stoi(argv[2]),stoi(argv[3]),stoi(argv[4]),stoi(argv[5]),stoi(argv[6]),stoull(argv[7]),argv[8]);
   }
}
