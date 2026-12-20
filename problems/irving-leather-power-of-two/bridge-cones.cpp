// A maximum for sparse failures of reach. The two parts are processed
// towards their common boundary. Each has six shared and one private line.
#define TRACK_LINES
#include "bridge-core.hpp"

// Exact four-line lookup
using Vec4 = array<unsigned char,16>;
set<array<unsigned char,33>> local4;
using Q4 = array<unsigned char,4>;
void match4(Q4 post,Q4 seen,Vec4 num,Vec4 cost,Q4 recent,int head){
 int c=0;
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(recent[i]==recent[j])c|=1<<(i*(i-1)/2+j);
 array<unsigned char,33> k{};
 k[32]=c;
 for(int i=0;i<16;i++){k[i]=num[i];k[i+16]=cost[i];}
 local4.insert(k);
 for(int s=3;s<16;s++)if(card(s)>=2){
    vector<int> a;for(int i=0;i<4;i++)if(s>>i&1)a.push_back(i);
    do {
      bool ok=true;Q4 t=post,z=seen,f=recent;
      for(int i=0;i<(int)a.size();i++) {
        int b=a[i],w=post[a[(i+1)%a.size()]];
        if(seen[b]>>w&1){ok=false;break;}
        z[b]|=1<<w;t[b]=w;f[b]=head;
      }
      if(!ok)continue;
      Vec4 y{},v{};
      for(int i=0;i<16;i++)if(num[i]){
        y[i|s]+=num[i]; v[i|s]=max(int(v[i|s]),int(cost[i])+card(s));
        if(!(i&s)){y[i]+=num[i];v[i]=max(v[i],cost[i]);}
      }
      match4(t,z,y,v,f,head+1);
    }while(next_permutation(a.begin()+1,a.end()));
 }
}
int group(int code,int bit){return __builtin_popcount((code&255)&(bit+(bit-1)));}
bool exact4(const Key&key,int code){
 unsigned char n[128]={},c[128]={};
 for(int i=2;i<(int)key.size();i+=3){int m=Byte(key[i]); n[m]=Byte(key[i+1]); c[m]=Byte(key[i+2]);}
 for(int i=2;i<(int)key.size();i+=3){
   int m=Byte(key[i]);if(card(m)!=4)continue;
   int x[4];int t=0;for(int j=1;j<128;j*=2)if(j&m)x[t++]=j;
   array<unsigned char,33> k{};
   for(int a=0;a<4;a++)for(int b=0;b<a;b++)if(group(code,x[a])==group(code,x[b]))k[32]|=1<<(a*(a-1)/2+b);
   for(int s=0;s<16;s++){
     int r=0;for(int a=0;a<4;a++)if(s>>a&1)r|=x[a];
     k[s]=n[r];k[s+16]=c[r];
   }
   if(!local4.count(k))return false;
 }
 return true;
}
// Upper bounds on the sum of two numbers of prior changes.
 // tr[x][y] (x>y) counts a man at one wire and a woman at another
 // who have not been paired. Zero is impossible and positive numbers
 // have one added. priv[x] has no offset and is for a couple at x.

void updateH(const Values&v,Values&o,const Action&e){
 int I[7]={};
 for(int i=0;i<width;i++){
   int mask=e.forced[1<<i];
   for(int b=mask;b;b&=b-1)I[__builtin_ctz(b)]|=1<<i;
 }
 for(int a=0;a<width;a++){
    int h=0;bool ea=card(I[a])>1;
    for(int i=I[a];i;i&=i-1) {
      int l=__builtin_ctz(i);
      if(!ea)h=max(h,int(v.priv[l]));
      else for(int j=i&(i-1);j;j&=j-1){
        int g=v.tr[__builtin_ctz(j)][l];
        if(g)h=max(h,g+1);
      }
    }
    o.priv[a]=max(int(o.priv[a]),min(h,12));
    for(int b=0;b<a;b++){
      if(I[a]==I[b]&&card(I[a])==2)continue;
      int q=0;
      for(int i=I[a];i;i&=i-1)for(int j=I[b];j;j&=j-1){
        int x=__builtin_ctz(i),y=__builtin_ctz(j);
        if(x!=y)q=max(q,int(v.tr[max(x,y)][min(x,y)]));
      }
      if(q)o.tr[a][b]=max(int(o.tr[a][b]),min(q+(int)ea+(card(I[b])>1),13));
    }
 }
}
using V = array<int,32>; // J, single and double, empty single and double
struct CV{V v; int cost,hi;};
vector<CV> front[2];long long hits[2];
bool below(const V&a,const V&b){
 for(int i=0;i<32;i++)if(a[i]>b[i])return false;
 return true;
}
void place(int a,V v,int cost,int height){
 ++hits[a];
 for(int i: {0,1}) {
  int start=(i?17:1);
  sort(v.begin()+start,v.begin()+start+5,greater<int>());
  sort(v.begin()+start+5,v.begin()+start+15,greater<int>());
 }
 auto&g=front[a];
 for(int i=(int)g.size()-1;i>=0;--i){
    if(height<=g[i].hi&&below(v,g[i].v))return;
    if(cost==g[i].cost&&height>=g[i].hi&&below(g[i].v,v)){
        swap(g[i],g.back());g.pop_back();
    }
 }
 g.push_back({v,cost,height});
}

void record(int t,int code,const Key&key,const Values&v){
 int exact[128]={};
 int common=127;
 for(int i=2;i<int(key.size());i+=3){
   int m=Byte(key[i]);exact[m]=Byte(key[i+1]);if(m)common&=m;
 }
 for(int p=1;p<128;p*=2)for(int u=1;u<128;u*=2){
   if(u==p)continue;
   int mask=127^p^u;
   int small[16],z=1;
   small[0]=0;
   for(int h=1;h<=2;h++)for(int d=mask;d;d=(d-1)&mask)if(card(d)==h)small[z++]=d;
   assert(z==16);
   // prefix of events below a fixed last event involving p,u
   if((common&(p|u))==(p|u)&&p<(1<<(code>>8))&&group(code,u)==1&&group(code,p)==1&&((code&((1<<(code>>8))-1))==1)){
     V a{};
     a[0]=v.u[127];
     for(int i=0;i<16;i++){
       int d=small[i];
       if(i>0)a[i]=v.u[127^d]-1;
       a[i+16]=exact[p|u|d];
     }
     place(0,a,t,v.priv[__builtin_ctz(p)]);
   }
   // remaining events, reversed to run directed towards the separator
   V b{};
   b[0]=v.u[127];
   for(int i=0;i<16;i++){
     int d=small[i],s=exact[d]+exact[d|p];
     if(i)b[i]=s;
     for(int j=0;j<16;j++)if(!(small[j]&d))b[16+j]-=s;
   }
   for(int i=0;i<16;i++){
     b[i+16]+=v.u[(mask^small[i])|p];
     b[i+16]=max(0,b[i+16]);
   }
   place(1,b,t,v.priv[__builtin_ctz(p)]);
 }
}

int score(const V&a,const V&b){
 int q=a[0]+b[0]-1;
 for(int i=1;i<32;i++)q+=a[i]*b[i];
 return q;
}
int main(int argc,char**argv){
 assert(argc<=2);
 match4(Q4{0,1,2,3},Q4{1,2,4,8},Vec4{1},Vec4{},Q4{0,0,0,0},1);printf("local %zu\n",local4.size());
 for(width=5;width<=7;width++){
  full=(1<<width)-1;
  for(auto &x:cache)vector<Action>().swap(x);
  string rootkey("\1\10\0\1\0",5);
  rootkey[0]=(1+(1<<width))&255;rootkey[1]=width;
  auto&root=level[0][rootkey];
  root.u[full]=1;for(int i=0;i<7;i++)for(int j=0;j<i;j++)root.tr[i][j]=1;
  int budget=min(37,width*(width-1));
    for(int t=0;t<=budget;t++){
   int best=0,nvalid=0;long long trans=0;
   for(auto &it:level[t]){
     auto&key=it.first;
     auto&v=it.second;
     int code=Byte(key[0])+256*Byte(key[1]);
     if(!exact4(key,code))continue;
     close(code);finish(code,key,v);
     best=max(best,int(v.u[full]));
     if(width==7)record(t,code,key,v);
     if(t<=budget-2){
       auto&ops=actions(code);
       for(const auto&e:ops)if(t+e.units<=budget){
         ++trans;
         if(!advance(key,e))continue;
         ++nvalid;
         auto&u=level[t+e.units][dst];
         if(width==7)updateH(v,u,e);
         for(const auto&p:e.plans){
           int z=0;
           for(int j=0;j<p.num;j++)z+=v.u[p.src[j]];
           assert(z<=65535);
           u.u[p.dst]=max(z,int(u.u[p.dst]));
         }
       }
     }
   }
   printf("%d %2d %zu %d %d %lld fronts %zu %zu\n",width,t,level[t].size(),best,nvalid,trans,front[0].size(),front[1].size());
   fflush(stdout);
   Table().swap(level[t]);
  }
 }
 // A smaller cost and larger height are both favourable. The retained
 // vectors are printed in a fixed order for the second calculation.
 for(int a=0;a<2;a++){
    sort(front[a].begin(),front[a].end(),[](const CV&x,const CV&y){
       if(x.cost!=y.cost)return x.cost<y.cost;
       if(x.hi!=y.hi)return x.hi>y.hi;
       return x.v<y.v;
    });
 }
 if(argc==2){
    FILE*f=fopen(argv[1],"w");
    assert(f);
    for(int a=0;a<2;a++)for(const auto&t:front[a]){
        fprintf(f,"%d %d %d",a,t.cost,t.hi);
        for(int k:t.v){assert(k>=0);fprintf(f," %d",k);}
        fprintf(f,"\n");
    }
    assert(!fclose(f));
 }
 int peak[21]={};
 long long pairs=0;
 for(const auto&t:front[0])for(const auto&u:front[1]){
    int cap=min(54,42+min(t.hi,u.hi));
    if(t.cost+u.cost>cap)continue;
    pairs++;
    int q=score(t.v,u.v);
    int room=min({20,cap-2*t.cost,37-t.cost});
    for(int r=0;r<=room;r++)peak[r]=max(peak[r],q);
 }
 printf("candidates %lld %lld admitted pairs %lld\n",hits[0],hits[1],pairs);
 for(int i=0;i<=20;i++)printf("middle %d bound %d\n",i,peak[i]);
 assert(peak[0]<=236&&peak[7]<=230&&peak[11]<=226&&peak[15]<=215&&peak[18]<=209);
 return 0;
}
