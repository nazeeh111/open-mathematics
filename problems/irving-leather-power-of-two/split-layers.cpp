// Splitting arbitrary full layers on sixteen couples.
// Build as C++17. All bounds are integer upper bounds. No external inputs.
// CHECK_MAPS audits the generation and reductions. CHECK_SHORT instead
// rules out the missing-pair threshold through fourteen layers.
#if defined(CHECK_MAPS) && defined(CHECK_SHORT)
#error Select only one verification mode
#endif
#ifdef NDEBUG
#error The verification requires assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <numeric>
#include <functional>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned long long;
static_assert(sizeof(U)==8);
using V=vector<int>;
using B=uint8_t;
// Incidences in a column occupy two bits per row.
using R=array<B,8>;
using Mask=array<B,256>;
using Vec=array<uint32_t,256>;
using Key=array<uint16_t,8>;
struct KH{
 size_t operator()(const Key&k)const{
    U x,y;memcpy(&x,&k[0],8);memcpy(&y,&k[4],8);
    x*=0x9e3779b97f4a7c15ull;y*=0xff51afd7ed558ccdull;
    x^=y^(y>>23);x^=x>>29;x*=0xbf58476d1ce4e5b9ull;return x^(x>>31);
 }
};
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
int c(int x,int i){return (x>>(2*i))&3;}
int size2(int x){return pc(x&0x5555)+2*pc(x&0xaaaa);}
int mask(int x){
 int m=0;for(int j=0;j<8;j++)if(c(x,j))m|=1<<j;
 return m;
}
const vector<V> pt{{2,2,2,2,2,2,2,2},{2,2,2,2,2,3,3},{2,2,3,3,3,3}};
int dim(int i){return (int)pt[i].size();}
int full(int i){return (1<<dim(i))-1;}
// An input labeling maps the new row names to the previous names.
struct Perm{
 R row{};Mask map{};
 explicit Perm(const R&r):row(r){
   for(int s=1;s<=255;s++)map[s]=map[s&(s-1)]|(1<<row[lo(s)]);
 }
 Key move(const Key&in) const{
    Key k{};
    int n=0;
    for(int t:in)if(t){
      int u=0;for(int x=t;x;){
        int j=lo(x)/2;
        u|=c(x,j)<<(2*row[j]);x&=~(3<<(2*j));
      }
      int b=n++;
      while(b>0&&k[b-1]>u){k[b]=k[b-1];b--;}
      k[b]=u;
    }
    return k;
 }
};
vector<Perm> perms[3];
struct Part{
 V code;
 R in{}; // original column labels in canonical order
 bool operator<(const Part&z)const{return code<z.code;}
};
// The connected blocks are recorded on the latest vertices.
// Code 100+10p is a component made entirely of pairs. Otherwise
// code 10p+q lists p pairs and q triples on the latest layer.
struct Shape{
 int t;
 V code,blocks,pure,sets;
 Mask weight{},cost{};
 V inn,out,all;
 Shape(int k,const V&defs):t(k),code(defs){
   V id(dim(t)),ord(dim(t));
   int p=0,q=count(pt[t].begin(),pt[t].end(),2);
   for(int f:defs){
     int z=0;
     for(int j=0;j<f%100/10;j++){id[p]=f;ord[p]=j;z|=1<<p++;}
     for(int j=0;j<f%10;j++){id[q]=f;ord[q]=j;z|=1<<q++;}
     blocks.push_back(z);if(f>=100)pure.push_back(z);
   }
   assert(q==dim(t)&&p==count(pt[t].begin(),pt[t].end(),2));
   for(int s=1;s<=full(t);s++){
      int w=0;
      for(int j=0;j<dim(t);j++)if(s>>j&1)w+=pt[t][j];
      weight[s]=w;
   }
   for(int s=0;s<=full(t);s++){
     int f=0;
     for(int i=0;i<(int)blocks.size();i++){
       int z=blocks[i];
       if(code[i]>=100){
          int a=lo(z),n=pc(z);
          for(int j=0;j<n;j++)if((s>>(a+j)&s>>(a+(j+1)%n))&1)f+=2;
       }else f+=max(0,2*int(weight[z&s])-int(weight[z]));
     }
     cost[s]=f;
     if(f==weight[s]&&weight[s]>=3&&weight[s]<=8&&
       (weight[s]<8||s<(full(t)^s)))sets.push_back(s);
   }
   assert(sets.size()<=15);
   for(int j=0;j<(int)perms[t].size();j++){
      auto&a=perms[t][j]; bool fixed=true,canon=true,same=true;
      for(int u=0;u<dim(t);u++){
        if(id[u]!=id[a.row[u]])same=false;
        if(ord[u]!=ord[a.row[u]])canon=false;
      }
      if(!same)continue;
      for(int v:blocks){
        if(a.map[v]!=v)fixed=false;
        if(find(blocks.begin(),blocks.end(),a.map[v])==blocks.end())same=false;
      }
      if(!same)continue;
      for(int v:pure){
        int b=lo(v),n=pc(v);
        for(int u=0;u<n;u++)if(cost[a.map[(1<<(b+u))|(1<<(b+(u+1)%n))]]!=cost[(1<<(b+u))|(1<<(b+(u+1)%n))])same=false;
      }
      if(!same)continue;
      if(fixed)inn.push_back(j);
      if(canon)out.push_back(j);
      all.push_back(j);
   }
   assert(inn.size()*out.size()==all.size());
 }
};
vector<Shape> shapes;
map<pair<int,V>,int> dict;

// In each component retain the whole internal transfer count when the
// previous or current events are all swaps, or if <= 8 people. In all
// remaining components mark how many links have an odd row, capped.
using Sig=array<B,36>;
map<pair<int,Sig>,pair<int,int>> identify;
int refine(int type0,int x,Key&order,R&cols){
   const auto&q0=shapes[type0];int y=q0.t,n=dim(y);
   Sig s{};
   for(int block:q0.blocks){
     int prior=0;bool oldpair=true,newpair=true;
     for(int j=0;j<n;j++)if(block>>j&1){prior|=cols[j];if(pt[y][j]==3)newpair=false;}
     int odd=0;
     for(int r=0;r<dim(x);r++)if((prior>>r&1)&&pt[x][r]==3)oldpair=false,odd++;
     if(oldpair||newpair||q0.weight[block]<=8){
       for(int i=0;i<n;i++)if(block>>i&1){
          for(int j=0;j<=i;j++)if(block>>j&1){
             int z=0;
             for(int r=0;r<dim(x);r++)if(prior>>r&1){
               int a=c(order[i],r),b=c(order[j],r);
               z += i==j?max(0,2*a-pt[x][r]):a*b*(4-pt[x][r]);
             }
             s[i*(i+1)/2+j]=z;
          }
       }
     }else{
       for(int i=0;i<n;i++)if(block>>i&1)
           s[i*(i+1)/2+i]=12+min(odd,2);
     }
   }
   if(!identify.count({type0,s})){
      Shape q=q0;int id=shapes.size();
      q.code.push_back(200+id);
      for(int v=0;v<=full(y);v++){
         int h=0;
         for(int block:q.blocks){
           int i=lo(block),a=s[i*(i+1)/2+i],u=v&block;
           if(a>=12){
              int dif=2*q.weight[u]-q.weight[block];
              h+=max({0,dif,(dif+a-12)/2});
           }else{
              for(int p=u;p;p&=p-1){
                int j=lo(p);
                for(int b=u&((2<<j)-1);b;b&=b-1)h+=s[j*(j+1)/2+lo(b)];
              }
           }
         }
         assert(h>=q.cost[v]);assert((h==q.weight[v])==(q.cost[v]==q.weight[v]));q.cost[v]=h;
      }
      q.inn.clear();q.out.clear();q.all.clear();
      set<V> names;
      for(int j:q0.all){
        auto&p=perms[y][j]; Sig z{};int k=0;
        for(int l=0;l<n;l++)for(int u=0;u<=l;u++){
           int a=p.row[l],b=p.row[u];
           if(a<b)swap(a,b);
           z[a*(a+1)/2+b]=s[k++];
        }
        auto ok=identify.emplace(make_pair(type0,z),make_pair(id,j));
        assert(ok.first->second.first==id);
        if(s==z){
           q.all.push_back(j);V a;for(int h:q.blocks)a.push_back(p.map[h]);
           if(names.insert(a).second)q.out.push_back(j);
           if(a==q.blocks)q.inn.push_back(j);
        }
      }
      assert(q.inn.size()*q.out.size()==q.all.size());
      shapes.push_back(q);
   }
   auto [idx,perm]=identify.at({type0,s});Key old=order;R b=cols;
   for(int j=0;j<n;j++){
      int k=perms[y][perm].row[j];order[j]=old[k];cols[j]=b[k];
   }
   return idx;
}
// One multiset of columns, canonically labeled at its output.
// A parallel incidence between a two-block and a three-block
// must use the other half of the original four-block at the third edge.
bool parallelOK(int x,int y,const Key&g) {
    for(int j=0;j<dim(y);++j)for(int i=0;i<dim(x);++i){
        if(c(g[j],i)!=2||pt[y][j]==pt[x][i])continue;
        if(pt[x][i]==2) {
            for(int k=0;k<dim(x);++k)if(c(g[j],k)==1&&pt[x][k]!=2)return false;
        }else{
            for(int k=0;k<dim(y);++k)if(c(g[k],i)==1&&pt[y][k]!=2)return false;
        }
    }
    return true;
}
struct Arc{
 int typ;
 int limit;
 Key order{};
 Mask need{};
 R cols{};
 Arc(int x,int y,const Key&m){
    vector<Part> parts;
    R un{};
    int n=dim(y);
    for(int j=0;j<n;j++)un[j]=mask(m[j]);
    int left=(1<<n)-1;
    while(left){
       int first=lo(left),u=un[first],v=0;
       while(true){
          int last=v;
          for(int k=0;k<n;k++)if(u&un[k]){u|=un[k];v|=1<<k;}
          if(v==last)break;
       }
       int d=0,e=0;
       bool pure=true;
       for(int i=0;i<dim(x);i++)if((u>>i&1)&&pt[x][i]!=2)pure=false;
       for(int i=0;i<n;i++)if(v>>i&1){if(size2(m[i])==2)d++;else e++;}
       pure=pure&&!e;
       Part a;
       a.code={d*10+e+(pure?100:0)};
       int r=0;
       if(pure){
         int z=first;
         for(int h=v;h;){
           a.in[r++]=z;
           h^=1<<z;
           if(!h)break;
           int next=-1;
           for(int i=0;i<n;i++)if((h>>i&1)&&(un[i]&un[z])){next=i;break;}
           assert(next>=0);z=next;
         }
         assert(un[z]&un[first]);
       }else{
         for(int w=2;w<=3;w++)for(int i=0;i<n;i++)if((v>>i&1)&&size2(m[i])==w)a.in[r++]=i;
       }
       assert(r==d+e);parts.push_back(a);left^=v;
    }
    sort(parts.begin(),parts.end());
    V key;
    int p=0,q=count(pt[y].begin(),pt[y].end(),2);
    for(auto&a:parts){
       int code=a.code[0];key.push_back(code);
       for(int j=0;j<code%100/10+code%10;j++){
          int h=a.in[j];int idx=size2(m[h])==2?p++:q++;
          order[idx]=m[h];cols[idx]=un[h];
       }
    }
    auto f=make_pair(y,key);
    if(!dict.count(f)){
      dict[f]=shapes.size();
      shapes.emplace_back(y,key);
    }
    typ=dict.at(f);
    if(x||y)typ=refine(typ,x,order,cols);
    limit=full(x);
    R joint{};
    V together;
    for(int i=0;i<dim(x);++i)joint[i]=1<<i;
    for(int j=0;j<n;++j)for(int i=0;i<dim(x);++i){
        if(c(order[j],i)!=2||pt[y][j]==pt[x][i])continue;
        if(pt[x][i]==2){
            for(int k=0;k<dim(x);++k)if(c(order[j],k)==1){
                assert(pt[x][k]==2);
                joint[i]|=1<<k; joint[k]|=1<<i;
            }
        }else{
            for(int k=0;k<n;++k)if(c(order[k],i)==1){
                assert(pt[y][k]==2);
                together.push_back((1<<j)|(1<<k));
            }
        }
    }
    // Close the equalities even on artificial overlapping ties.
    // In an actual split graph the ties at one end are disjoint.
    for(int k=0;k<dim(x);k++)for(int i=0;i<dim(x);i++)
        if(joint[i]>>k&1)joint[i]|=joint[k];
    // Need is the actual immediate demand with the two copies of
    // any known preceding four-cycle either both forced or both free.
    for(int v=1;v<(1<<n);v++){
        int i=lo(v);
        int d=need[v&(v-1)];
        for(int a=cols[i];a;a&=a-1)d|=joint[lo(a)];
        need[v]=d;
    }
    for(int a:together){
        assert(x>0);
        // 255 indexes a zero sentinel because the preceding layer
        // must have at least one triple and hence fewer than 8 vertices.
        for(int v=1;v<(1<<n);v++)if((v&a)&&(v&a)!=a)need[v]=255;
    }
 }
 int internal(int s) const{
    int d=0;int y=shapes[typ].t;
    for(int j=0;j<dim(y);j++){
      if((cols[j]&s)==cols[j])d+=pt[y][j];
      else if(pt[y][j]==3&&(cols[j]&s)){
        int r=0;
        for(int x=cols[j]&s;x;x&=x-1)r+=c(order[j],lo(x));
        d+=(r==2);
      }
    }
    return d;
 }
};
vector<Arc> edges[3];
unordered_map<Key,int,KH> indexOf[3];
// Generate a sorted multiset within each column size. Keep all rows labeled.
struct Generator{
 int t,b,w;
 V poss[4];Key columns{};
 void make(int x){
    t=x;
    int cap=0;
    for(int i=0;i<dim(t);i++)cap|=pt[t][i]<<(2*i);
    for(int e=1;e<=cap;e++){
       int n=size2(e);if(n<2||n>3)continue;
       bool ok=true;
       for(int j=0;j<dim(t);j++)if(c(e,j)>1&&(pt[t][j]==2&&n==2))ok=false;
       if(ok)poss[n].push_back(e);
    }
    for(b=0;b<=2;b++){
       int ct=edges[x].size();rec(0,cap,0);
       printf("%d->%d maps %zu shapes %zu\n",x,b,edges[x].size()-ct,shapes.size());fflush(stdout);
    }
 }
 void rec(int j,int rem,int low){
    if(j==dim(b)){
       assert(rem==0);
       Key a=columns;
       if(!parallelOK(t,b,a))return;
       for(int u=j;u<8;u++)a[u]=0;
       sort(a.begin(),a.begin()+j);
       indexOf[t].emplace(a,edges[t].size());
       edges[t].emplace_back(t,b,a);return;
    }
    int h=pt[b][j];
    if(!j||h!=pt[b][j-1])low=0;
    for(int p:poss[h])if(p>=low){
       bool ok=true;
       for(int r=p;r;){int i=lo(r)/2;if(c(rem,i)<c(p,i)){ok=false;break;}r&=~(3<<(2*i));}
       if(ok){columns[j]=p;rec(j+1,rem-p,p);}
    }
 }
};
// An age is 16 times the closed run length plus an entrance cost.
using Ages=array<B,16>;
struct State{
 int typ=0;
 Ages age{};
 bool operator<(const State&z) const{ return typ!=z.typ?typ<z.typ:age<z.age; }
 State rename(const Perm&p)const{
    auto&q=shapes[typ];State z;z.typ=typ;int i=0;
    for(int s:q.sets){
       int x=p.map[s];
       if(q.weight[x]==8)x=min(x,full(q.t)^x);
       auto it=find(q.sets.begin(),q.sets.end(),x);assert(it!=q.sets.end());
       z.age[i++]=age[it-q.sets.begin()];
    }
    return z;
 }
 State norm()const{
    State z=*this;auto&q=shapes[typ];
    for(int j:q.out)z=min(z,rename(perms[q.t][j]));
    return z;
 }
 void print()const{
    auto&q=shapes[typ];printf(" [%d:",q.t);
    for(int x:q.code)printf(" %d",x);
    printf(" /");for(int i=0;i<(int)q.sets.size();i++)printf(" %d.%d",age[i]/16,age[i]%16);
    printf("]");
 }
};
// Compute forced exits and whether a new closed run extends an old one.
struct Act{
 int e;
 Ages leave{},from{};
 Act(const Shape&q,int h):e(h){
    auto&g=edges[q.t][e];auto&n=shapes[g.typ];
    for(int i=0;i<(int)q.sets.size();i++)leave[i]=g.internal(q.sets[i]);
    for(int i=0;i<(int)n.sets.size();i++){
       int w=n.weight[n.sets[i]];
       int s=g.need[n.sets[i]];assert(w==q.weight[s]);
       if(w==8)s=min(s,full(q.t)^s);
       int a=q.cost[s];assert(a<=w);
       if(a==w){
         auto it=find(q.sets.begin(),q.sets.end(),s);assert(it!=q.sets.end());
         from[i]=it-q.sets.begin();
       }else from[i]=32+a;
    }
 }
 bool operator()(const Shape&q,const Ages&old,State&z)const{
    for(int i=0;i<(int)q.sets.size();i++){
       int w=q.weight[q.sets[i]],u=old[i]/16;
       if(u>=w-2&&int(old[i]%16)+leave[i]>w*(w-1-u))return false;
    }
    // Every byte is part of the map key, also when fewer sets survive.
    z=State{};
    z.typ=edges[q.t][e].typ;
    auto&n=shapes[z.typ];
    for(int i=0;i<(int)n.sets.size();i++){
       int a=from[i];z.age[i]=a>=32?a:old[a]+16;
       if(z.age[i]>16*(n.weight[n.sets[i]]-1))return false;
    }
    return true;
 }
};
vector<vector<Act>> go;
#ifdef CHECK_MAPS
#include "split-audit.hpp"
#endif
void init(){
 for(int t=0;t<3;t++){
    R x{};iota(x.begin(),x.begin()+dim(t),0);
    do{bool ok=true;for(int j=0;j<dim(t);j++)if(pt[t][j]!=pt[t][x[j]])ok=false;
       if(ok)perms[t].emplace_back(x);
    }while(next_permutation(x.begin(),x.begin()+dim(t)));
 }
 edges[0].reserve(962291);edges[1].reserve(341034);edges[2].reserve(125400);
 for(int t=0;t<3;t++){
    Generator().make(t);
    assert(edges[t].size()==indexOf[t].size());
 }
 #ifdef CHECK_MAPS
 verify_tables();
 #endif
 go.resize(shapes.size());
 size_t actions=0,types=0;

 for(int i=0;i<(int)shapes.size();i++){
    auto &q=shapes[i];int t=q.t;
    if(q.code.back()<200&&(t||q.pure.size()<q.blocks.size()))continue;
    // The input orbit representatives depend only on the row group.
    static map<pair<int,V>,int> earlier;
    auto ins=earlier.emplace(make_pair(t,q.inn),i);
    if(!ins.second){
      const auto&old=go[ins.first->second];
      go[i].reserve(old.size());
      for(const Act&a:old)go[i].emplace_back(q,a.e);
    }else{
    vector<bool> seen(edges[t].size());
    go[i].reserve(edges[t].size()/q.inn.size()+100);

    for(int h=0;h<(int)edges[t].size();h++){
       if(seen[h])continue;
       auto&g=edges[t][h];
       for(int j:q.inn){
           auto x=perms[t][j].move(g.order);int k=indexOf[t].at(x);
           assert(edges[t][k].typ==g.typ);
           #ifdef CHECK_MAPS
           if(!seen[k])verify_move(t,j,h,k);
           #endif
           seen[k]=true;
       }
       assert(seen[h]);go[i].emplace_back(q,h);
    }
    assert(all_of(seen.begin(),seen.end(),[](bool x){return x;}));
    }
    stable_sort(go[i].begin(),go[i].end(),[t](const Act&a,const Act&b){int x=edges[t][a.e].typ,y=edges[t][b.e].typ;return x!=y?x<y:a.from!=b.from?a.from<b.from:a.e<b.e;});
    if(i%25==0){printf("at shape %d actions %zu\n",i,actions);fflush(stdout);}
    actions+=go[i].size(); types++;
 }
 printf("used shapes %zu actions %zu\n",types,actions);fflush(stdout);
}
using Table=map<State,Vec>;
// Quotient by permutations of equal blocks, symmetrizing within them.
void fold(const Table&raw,Table&active){
 for(auto&[s,v]:raw){
   State a=s.norm();auto&q=shapes[s.typ];auto&w=active[a];
   for(int j:q.out){
     auto&p=perms[q.t][j];
     if(a<s.rename(p))continue;
     for(int i=0;i<=full(q.t);i++)w[i]=max(w[i],v[p.map[i]]);
   }
 }
 for(auto&[s,v]:active){
    auto&q=shapes[s.typ];auto u=v;
    for(int j:q.inn){
       auto&p=perms[q.t][j];
       for(int i=0;i<=full(q.t);i++)v[i]=max(v[i],u[p.map[i]]);
    }
 }
}
template<int n>
inline void update(const Vec&v,const Arc&g,Vec&w){
 uint32_t z[1<<n];
 for(int i=0;i<(1<<n);i++)z[i]=v[g.need[i]];
 for(int b=1;b<(1<<n);b*=2)
   for(int j=0;j<(1<<n);j+=2*b)
     for(int i=j;i<j+b;i++)z[i]+=z[i+b];
 for(int i=0;i<(1<<n);i++)w[i]=max(w[i],z[i]);
}
void step(const Vec&v,const Arc&g,Vec&w){
 switch(shapes[g.typ].t){
   case 0:update<8>(v,g,w);break;
   case 1:update<7>(v,g,w);break;
   case 2:update<6>(v,g,w);break;
   default:assert(false);
 }
}
#ifdef CHECK_SHORT
constexpr U bound=190112;
#else
constexpr U bound=195472;
#endif
Table layers[15];

Vec initial(int t){
    Vec v{};
    for(int i=0;i<=full(t);i++)v[i]=1u<<(dim(t)-pc(i));
    return v;
}
State start(const Arc&g){
    State s;
    s.typ=g.typ;
    auto&q=shapes[s.typ];
    fill_n(s.age.begin(),q.sets.size(),B(32));
    return s;
}

// If two compatible source states lead to the same destination, only
// the larger vector is needed. This optional shortcut changes no maximum.
using Item=Table::value_type;
void advanceGroup(vector<Item*>&S,Table&raw,size_t&ng,size_t&executed){
    int qid=S.front()->first.typ;
    auto&q=shapes[qid];
    int m=S.size();
    sort(S.begin(),S.end(),[](Item*a,Item*b){
        return a->second[0]>b->second[0];
    });
    vector<vector<int>> above(m);
    for(int i=0;i<m;i++)for(int j=0;j<i;j++){
        bool ok=true;
        for(int h=1;h<=full(q.t);h++)if(S[j]->second[h]<S[i]->second[h]){ok=false;break;}
        if(ok)above[i].push_back(j);
    }
    vector<Vec*> cache(m);
    vector<int> flag(m);
    int stamp=0;
    const Act* last=nullptr;
    for(auto&h:go[qid]){
        auto&g=edges[q.t][h.e];
        bool changed=!last||edges[q.t][last->e].typ!=g.typ||last->from!=h.from;
        if(changed){
            last=&h;
            fill(cache.begin(),cache.end(),nullptr);
        }
        ++stamp;
        for(int i=0;i<m;i++){
            const auto&[s,v]=*S[i];
            State a;
            if(!h(q,s.age,a))continue;
            ng++;
            if(!cache[i])cache[i]=&raw[a];
            bool skip=false;
            flag[i]=stamp;
            for(int j:above[i]){
                if(flag[j]==stamp&&cache[j]==cache[i]){skip=true;break;}
            }
            if(!skip){step(v,g,*cache[i]);executed++;}
        }
    }
}
void forward(){
    for(int x=0;x<3;x++)for(auto&g:edges[x]){
        assert(g.need[0]==0);
        for(int j=1;j<=full(shapes[g.typ].t);j++)
            assert(g.need[j]!=0);
    }
    Table raw;
    for(int type=0;type<3;type++){
        Vec v=initial(type);
        for(auto&g:edges[type])step(v,g,raw[start(g)]);
    }
    fold(raw,layers[2]);
    printf("width of last layer: 8 7 6\n");
    for(int t=2;t<=14;t++){
        auto& active=layers[t];
        int best[3]={},count[3]={};
        U digest=0;
        for(auto&[s,v]:active){
            int k=shapes[s.typ].t;
            count[k]++;
            for(int j=0;j<=full(k);j++){
                assert(1<=v[j] && v[j]<=v[0]);
                digest=digest*1000003+v[j];
            }
#ifdef CHECK_SHORT
            assert(v[0]<(t==14?195472:bound));
#else
            assert(v[0]<bound);
#endif
            best[k]=max(best[k],int(v[0]));
        }
        printf("%2d states %4d %4d %4d best %6d %6d %6d digest %016llx",
               t,count[0],count[1],count[2],best[0],best[1],best[2],digest);
        if(t==14){puts("");fflush(stdout);break;}
        raw.clear();
        size_t ng=0,executed=0;
        vector<vector<Item*>> S(shapes.size());
        for(auto&x:active)S[x.first.typ].push_back(&x);
        for(auto&G:S)if(!G.empty())advanceGroup(G,raw,ng,executed);
        printf(" transitions %zu evaluated %zu\n",ng,executed);fflush(stdout);
        fold(raw,layers[t+1]);
    }
}

using Wgt=vector<pair<int,int>>;
// Possible suffixes, with a bit for the occurrence of a triple.
using Choices=map<Wgt,bool>;
using Wanted=map<State,Choices>;
void insertChoice(Choices& L,const Wgt&w,bool odd){
    auto it=L.emplace(w,odd);
    if(odd)it.first->second=true;
}

// Transpose the superset sum, then combine demands with identical ancestors.
Wgt project(const Arc&g,const Wgt&u) {
    U temp[256]{},out[256]{};
    int n=dim(shapes[g.typ].t);
    for(auto [a,b]:u)temp[a]=b;
    for(int b=1;b<1<<n;b*=2)
       for(int j=0;j<1<<n;j+=2*b)for(int i=j;i<j+b;++i)temp[i+b]+=temp[i];
    for(int j=0;j<(1<<n);j++){
        int d=g.need[j];
        assert(d<=g.limit || (d==255 && g.limit<255));
        if(d<=g.limit)out[d]+=temp[j];
    }
    Wgt z;
    for(int j=0;j<=g.limit;j++)if(out[j]){assert(out[j]<=1000000);z.emplace_back(j,int(out[j]));}
    return z;
}
U evalw(const Vec&z,const Wgt&u){
    U v=0;
    for(auto [a,b]:u)v+=U(z[a])*b;
    return v;
}
Wgt turn(const Perm&p,const Wgt&u){
 Wgt w=u;
 for(auto&a:w)a.first=p.map[a.first];
 sort(w.begin(),w.end());
 return w;
}

struct Batch {
    struct Term {
        int lo;
        const Wgt* w;
        bool odd;
    };
    vector<Term> tests;
    Choices data;
    // If the leading coordinate alone loses more than the entire margin,
    // this suffix cannot tie. All other losses are nonnegative.
    void prepare(const Vec&u){
        for(auto&[w,odd]:data){
            assert(w[0].first==0 && w[0].second==1);
            U k=evalw(u,w);
            assert(bound<=k && k<1000000);
            tests.push_back({int(bound)+int(u[0])-int(k),&w,odd});
        }
        sort(tests.begin(),tests.end(),[](Term x,Term y){return x.lo<y.lo;});
    }
};
using Batches=vector<map<Ages,Batch>>;

// Translate suffixes back to every possible raw labeling. A permutation
// p acts on the ages by precomposition and on the covector by its inverse.
void expand(const Wanted&cur,const Table&higher,Batches&weights){
    for(auto&[s,W]:cur){
        auto&q=shapes[s.typ];
        for(int j:q.all){
            auto&p=perms[q.t][j];
            R inv{};
            for(int i=0;i<dim(q.t);i++)inv[p.row[i]]=i;
            Perm r(inv);
            auto&bucket=weights[s.typ][s.rename(p).age];
            for(auto&[w,odd]:W)insertChoice(bucket.data,turn(r,w),odd);
        }
    }
    size_t rawCount=0;
    for(int j=0;j<int(weights.size());j++)for(auto&[ages,batch]:weights[j]){
        State raw{j,ages},s=raw.norm();
        Vec u{};
        const auto&v=higher.at(s);
        auto&q=shapes[j];
        bool hit=false;
        for(int k:q.all){
            auto&p=perms[q.t][k];
            if(raw.rename(p).age!=s.age)continue;
            for(int i=0;i<=full(q.t);i++){
                if(hit)assert(u[p.map[i]]==v[i]);
                u[p.map[i]]=v[i];
            }
            hit=true;
        }
        assert(hit);
        batch.prepare(u);
        rawCount+=batch.tests.size();
    }
    printf(" raw %zu",rawCount);
}

void pull(int t,Wanted&cur){
    printf("from %2d",t);fflush(stdout);
    Wanted found;
    Batches weights(shapes.size());
    if(t<14)expand(cur,layers[t+1],weights);
    vector<vector<const Act*>> consider(shapes.size());
    for(int i=0;i<int(shapes.size());i++){
        const auto&q=shapes[i];
        for(const Act&h:go[i]){
            auto&g=edges[q.t][h.e];
            if(t==14||!weights[g.typ].empty())consider[i].push_back(&h);
        }
    }
    Wgt initw{{0,1}};
    Batch startBatch;
    startBatch.tests.push_back({0,&initw,false});
    U count=0,peak=0,ties=0;
    for(auto&[s,v]:layers[t]){
        auto&q=shapes[s.typ];
        State before{-1};
        const Batch* wk=nullptr;
        for(auto ph:consider[s.typ]){
            State a;
            auto&h=*ph;
            if(!h(q,s.age,a))continue;
            const Arc&g=edges[q.t][h.e];
            if(t==14)wk=&startBatch;
            else if(a.typ!=before.typ||a.age!=before.age){
                auto&choices=weights[a.typ];
                auto it=choices.find(a.age);
                wk=it==choices.end()?nullptr:&it->second;
                before=a;
            }
            if(!wk)continue;
            Vec z{};
            if(t<14)step(v,g,z);
            else for(int j=full(shapes[g.typ].t);j>=0;j--)z[0]+=v[g.need[j]];
            for(auto&term:wk->tests){
                if(int(z[0])<term.lo)break;
                auto&w=*term.w;
                U k=evalw(z,w);
                count++;
                peak=max(peak,k);
                if(k<bound)continue;
                if(k==bound)ties++;
                auto d=project(g,w);
                assert(evalw(v,d)==k);
                insertChoice(found[s],d,term.odd||shapes[a.typ].t!=0);
            }
        }
    }
    size_t kept=0,mixed=0;
    for(auto&[s,G]:found){
        kept+=G.size();
        for(auto&[w,odd]:G)mixed+=odd || shapes[s.typ].t!=0;
    }
    printf(" scores %llu peak %llu ties %llu states %zu forms %zu mixed %zu\n",
           count,peak,ties,found.size(),kept,mixed);
    fflush(stdout);
    cur.swap(found);
}

void last(const Wanted&cur){
    Batches weights(shapes.size());
    printf("from  1");
    expand(cur,layers[2],weights);
    U peak=0,ties=0,oddTies=0;
    for(int t=0;t<3;t++){
        Vec v=initial(t);
        for(const Arc&g:edges[t]){
            auto&wt=weights[g.typ];
            auto it=wt.find(start(g).age);
            if(it==wt.end())continue;
            Vec z{};
            step(v,g,z);
            for(auto&term:it->second.tests){
                U k=evalw(z,*term.w);
                peak=max(peak,k);
                if(k==bound){
                    ++ties;
                    if(t||shapes[g.typ].t||term.odd)++oddTies;
                }
            }
        }
    }
    printf(" peak %llu ties %llu mixed %llu\n",peak,ties,oddTies);
    fflush(stdout);
#ifdef CHECK_SHORT
    assert(peak<bound);
#else
    assert(peak==bound && ties>0 && !oddTies);
#endif
}

int main(){
    init();
#ifdef CHECK_MAPS
    verify_actions();
    puts("map and transition audit passed");
#else
    forward();
    Wanted cur;
#ifdef CHECK_SHORT
    // The target is attached to the final empty coordinate.
    for(auto&[s,v]:layers[14])if(v[0]>=bound)
        insertChoice(cur[s],Wgt{{0,1}},shapes[s.typ].t!=0);
    printf("short test starts with %zu eligible states\n",cur.size());fflush(stdout);
    for(int t=13;t>=2 && !cur.empty();--t)pull(t,cur);
#else
    for(int t=14;t>=2;--t)pull(t,cur);
#endif
    last(cur);
#endif
}
