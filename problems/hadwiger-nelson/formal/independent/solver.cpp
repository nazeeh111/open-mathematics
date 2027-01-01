// Portable, independent execution of the paper's monadic resolution checks.
// Adapted from OpenAI, "The chromatic number of the Euclidean plane is seven",
// build/verification/solver.rs, a2bbc6fd79ca59f967fa6599169d1e688ca75185.
// Apache-2.0. Changes: C++17 port, separate immutable proof clauses, bounds checks,
// direct indexes for literals, and no packed arena or tagged binary watch records.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "This program requires assertions."
#endif
using namespace std;
using I=int;
using L=int;
using C=vector<L>;
using Id=int;
using Long=long long;
static_assert(sizeof(int)==4);
static int rd(){
  I n=0;
  assert(fread(&n,4,1,stdin)==1);
  return n;
}
static void wr(I n){assert(fwrite(&n,4,1,stdout)==1);}
static L lit(I n){assert(n!=0 && n>-(1<<30) && n<(1<<30));return 2*(abs(n)-1)+(n<0);}
static int var(L l){return l>>1;}
static int num(L l){return (l&1?-1:1)*(var(l)+1);}
struct End {enum Kind {contradiction,obligation,assumption} kind; int x;};
using Proof=vector<pair<Id,L>>;

// Only the checker can issue learned clauses. Marks record literals made
// false by negating the proposed clause and propagating its reasons.
// Input simplification is confined to tautologies, duplicates and root units.
class Checker {
  vector<unsigned char> fixed;
  vector<uint64_t> marks;
  uint64_t epoch=0;
  vector<C> verified;
  bool falseHere(L p)const{return fixed.at(p)||marks.at(p)==epoch;}
  void begin(){assert(++epoch!=0);}
  Id store(const C& c){
    assert(verified.size()<INT_MAX);
    verified.push_back(c);return int(verified.size())-1;
  }
public:
  vector<bool> universal;
  vector<pair<L,L>> goals;
  void addVariable(bool g){
    assert(universal.size()<(1u<<30));
    universal.push_back(g);
    fixed.resize(fixed.size()+2);
    marks.resize(fixed.size());
  }
  void addGoal(L a,L b){
    assert(universal.at(var(a)) && size_t(var(b))<universal.size());
    goals.emplace_back(a,b);
  }
  Id input(const C& c){
    begin(); C kept;
    for(L q:c){
      if(falseHere(q^1))return -1;
      if(!falseHere(q)){marks[q]=epoch;kept.push_back(q);}
    }
    return store(kept);
  }
  const C& get(Id id)const{return verified.at(id);}
  void root(Id id,L p){
    for(L q:get(id))assert(q==p||fixed.at(q));
    fixed.at(p^1)=1;
  }
  Id prove(const C& proposed,const Proof& steps,End end){
    begin();for(L q:proposed)marks.at(q)=epoch;
    for(auto i=steps.rbegin();i!=steps.rend();++i){
      auto [id,p]=*i;
      for(L q:get(id))assert(q==p||falseHere(q));
      marks.at(p^1)=epoch;
    }
    if(end.kind==End::contradiction){
      for(L q:get(end.x))assert(falseHere(q));
    }else if(end.kind==End::assumption){
      assert(falseHere(end.x)&&falseHere(end.x^1));
    }else{
      for(L q:proposed)assert(universal.at(var(q)));
      auto [h,w]=goals.at(end.x);
      assert(falseHere(h^1)&&falseHere(w));
    }
    return store(proposed);
  }
  void collect(vector<pair<Id,Long>>& active,vector<C>& database,Long time){
    vector<C> retained,ordered;
    size_t n=0;
    for(auto [id,until]:active){
      if(until<time)continue;
      const auto& proof=get(id);
      if(any_of(proof.begin(),proof.end(),[&](L q){return fixed.at(q^1);}))continue;
      C kept;
      for(L q:proof)if(!fixed.at(q))kept.push_back(q);
      assert(kept.size()>=2);
      C pending;
      for(L q:database.at(id))if(!fixed.at(q))pending.push_back(q);
      C u=kept,v=pending;sort(u.begin(),u.end());sort(v.begin(),v.end());
      assert(u==v);
      active[n]={int(n),until};
      ++n;retained.push_back(std::move(kept));ordered.push_back(std::move(pending));
    }
    active.resize(n);verified.swap(retained);database.swap(ordered);
  }
};
struct Node {
  int level=0,why=-1,phase=1,pos=-1,group=0,needed=0;
  bool seen=false;
};
struct Search {
  Checker k;
  vector<C> db;
  vector<Node> nodes;
  vector<pair<int,double>> score;
  C must[2],heaps[2],trail,values,order,conclusion,done;
  int curr[2]={},level=0,empty=-1,tick=0;
  size_t next=0;
  vector<vector<pair<L,Id>>> watch;
  vector<pair<Id,Long>> active;
  Proof steps;
  double gain=1,slow=0,fast=0;
  Long decisions=0,probes=0,conflicts=0,clean=0;
  bool sticky=false;
  Long work()const{return conflicts+probes+decisions/128;}
  void lift(int x){
    auto& h=heaps[nodes[x].group];int i=nodes[x].pos;
    if(i<0){
      if(score[x].first<0)return;
      i=int(h.size());h.push_back(x);
    }
    while(i>0){
      int y=h[(i-1)/2];
      if(score[y]>=score[x])break;
      h[i]=y;nodes[y].pos=i;i=(i-1)/2;
    }
    h[i]=x;nodes[x].pos=i;
  }
  void make(bool g,int priority){
    const int x=int(nodes.size());
    nodes.emplace_back();nodes.back().group=int(g);
    k.addVariable(g);values.resize(2*nodes.size());watch.resize(values.size());
    if(priority==0)must[g].push_back(x);
    score.emplace_back(priority,0.0);lift(x);
  }
  int pick(int g,double threshold){
    auto& h=heaps[g];
    while(!h.empty()){
      int x=h[0];
      if(!values[2*x]){
        if(score[x]<make_pair(0,gain*threshold)){
          for(int y:must[g])if(!values[2*y])return y;
          return -1;
        }
        return x;
      }
      nodes[x].pos=-1;int y=h.back();h.pop_back();
      if(h.empty())break;
      int i=0;
      while(2*i+1<int(h.size())){
        int j=2*i+1;
        if(j+1<int(h.size())&&score[h[j+1]]>score[h[j]])++j;
        int z=h[j];
        if(score[z]<=score[y])break;
        h[i]=z;nodes[z].pos=i;i=j;
      }
      h[i]=y;nodes[y].pos=i;
    }
    if(threshold<0){
      while(curr[g]<int(nodes.size())){
        int x=curr[g];if(nodes[x].group==g&&!values[2*x])return x;++curr[g];
      }
    }
    return -1;
  }
  void put(L p,Id why){
    auto& a=nodes[var(p)];a.level=level;a.why=why;a.phase=p&1;
    values[p]=1;values[p^1]=-1;trail.push_back(p);
    if(!level)k.root(why,p);
  }
  void decide(L p){++decisions;++level;put(p,-1);}
  void choose(int x){decide(2*x+nodes[x].phase);}
  void jump(int l){
    while(!trail.empty()){
      int x=var(trail.back());
      if(nodes[x].level<=l)break;
      values[2*x]=values[2*x+1]=0;trail.pop_back();
      if(nodes[x].pos<0)lift(x);
      int& t=curr[nodes[x].group];t=min(t,x);
    }
    next=min(next,trail.size());level=l;
  }
  void link(Id id){
    const C& c=db.at(id);assert(c.size()>=2);
    watch[c[0]^1].emplace_back(c[1],id);watch[c[1]^1].emplace_back(c[0],id);
  }
  void attach(Id id){
    assert(int(db.size())==id);
    db.push_back(k.get(id));
  }
  void add(const C& raw){
    Id id=k.input(raw);if(id<0)return;
    attach(id);C& c=db[id];
    if(c.empty()){empty=id;return;}
    if(c.size()==1){jump(0);put(c[0],id);return;}
    active.emplace_back(id,LLONG_MAX);
    if(!level){link(id);return;}
    auto rank=[&](L p){return values[p]<0?nodes[var(p)].level:INT_MAX;};
    for(size_t i=0;i<2;i++){
      size_t j=i;
      for(size_t t=i+1;t<c.size();t++)if(rank(c[t])>=rank(c[j]))j=t;
      swap(c[i],c[j]);
    }
    L p=c[0];int a=rank(p),b=rank(c[1]);link(id);
    if(a!=INT_MAX)derive({End::contradiction,id});
    else if(b!=INT_MAX&&(!values[p]||nodes[var(p)].level>b)){jump(b);put(p,id);}
  }
  Id propagate(){
    while(next<trail.size()){
      L p=trail[next++];
      auto& w=watch[p];size_t j=0;
      for(size_t i=0;i<w.size();++i){
        auto [b,id]=w[i];
        if(values[b]>0){w[j++]=w[i];continue;}
        C& c=db[id];L f=p^1,x=c[0]^c[1]^f;
        if(c.size()>2){
          if(values[x]>0){w[j++]={x,id};continue;}
          size_t a=2;while(a<c.size()&&values[c[a]]<0)++a;
          if(a<c.size()){
            assert((c[a]^1)!=p);
            watch[c[a]^1].emplace_back(x,id);
            swap(c[a],c[c[1]==f]);continue;
          }
        }
        w[j++]={x,id};
        if(values[x]<0){
          w.erase(w.begin()+j,w.begin()+i+1);return id;
        }
        put(x,id);
      }
      w.resize(j);
    }
    return -1;
  }
  Id derive(End end){
    int remaining=0;
    bool bump=true;
    conclusion.clear();steps.clear();
    auto mark=[&](int x){
      auto& a=nodes[x];if(!a.seen&&a.level>0){
        a.seen=true;nodes.at(a.level-1).needed++;remaining++;
      }
    };
    if(end.kind==End::contradiction){
      for(auto p:db.at(end.x))mark(var(p));
    }else if(end.kind==End::obligation){
      auto [h,w]=k.goals.at(end.x);
      if(!values[h]){conclusion.push_back(h^1);bump=false;}else mark(var(h));
      mark(var(w));
    }else{
      conclusion.push_back(end.x^1);mark(var(end.x));bump=false;
    }
    size_t i=trail.size();
    while(remaining){
      L p=trail.at(--i);int x=var(p);auto& a=nodes[x];
      if(!a.seen)continue;
      a.seen=false;remaining--;
      int l=a.level,id=a.why;
      if(bump){score[x].first=max(0,score[x].first);score[x].second+=gain;lift(x);}
      bool ok=end.kind==End::contradiction||(end.kind==End::obligation?k.universal[x]:id<0);
      if(--nodes.at(l-1).needed==0&&ok)conclusion.push_back(p^1);
      else{
        steps.emplace_back(id,p);
        for(L q:db.at(id))if(q!=p)mark(var(q));
      }
    }
    auto z=conclusion.size();
    Id id=k.prove(conclusion,steps,end);attach(id);
    if(end.kind==End::assumption)return id;
    if(!z)empty=id;
    else{
      int back=0;
      if(z>=2){
        link(id);
        active.emplace_back(id,z<=2?LLONG_MAX:conflicts+(z<=5?18000:3500));
        back=nodes[var(conclusion[1])].level;
      }
      jump(back);put(conclusion[0],id);
    }
    if(bump){
      ++conflicts;++tick;gain*=1.025;
      if(gain>1e100){for(auto& x:score)x.second*=1e-100;gain*=1e-100;}
      double rate=1./conflicts;
      fast+=(z-fast)*max(rate,.03);slow+=(z-slow)*max(rate,.001);
    }
    return id;
  }
  bool close(){
    int id=propagate();if(id<0)return true;
    derive({End::contradiction,id});return false;
  }
  void promote(size_t i){rotate(order.begin(),order.begin()+i,order.begin()+i+1);}
  bool scan(){
    for(size_t i=0;i<order.size();++i){
      int j=order[i];auto [h,w]=k.goals[j];
      if(values[w]<0&&values[h]>=0){
        if(values[h]>0)promote(i);
        derive({End::obligation,j});return false;
      }
    }
    return true;
  }
  bool probe(int base,L w,double rate,Long stop){
    ++probes;
    if(!values[w])decide(w);
    for(;;){
      if(close()){
        int x=pick(0,rate);if(x<0)x=pick(1,rate);
        if(x<0)return true;
        choose(x);
      }else if(level<=base||empty>=0)return false;
      else if(work()>=stop){jump(base);return false;}
    }
  }
  Id solve(const C& a,const C& opt,vector<unsigned char>& bytes){
    assert(opt.size()>=5);
    int l=0;
    for(L p:a)if(values.at(p)>0){
      auto& t=nodes[var(p)];if(t.why<0&&t.level==l+1)++l;
    }
    sticky=opt[1]<0;
    if(!sticky)jump(l);
    Long stop=opt[0]<0?LLONG_MAX:work()+opt[0];
    auto save=[&]{
      if(opt.size()==5)for(size_t x=0;x<values.size();x+=2)bytes.push_back(values[x]+1);
      else for(size_t j=5;j<opt.size();++j)bytes.push_back(1+values.at(2*(opt[j]-1)));
    };
    for(;;){
      if(empty>=0)return empty;
      if(!close())continue;
      if(conflicts>=clean){
        if(level){jump(0);continue;}
        for(auto& w:watch)w.clear();
        k.collect(active,db,conflicts);
        for(auto z:active)link(z.first);
        clean=conflicts+8000;
      }
      if(tick>=80&&fast>slow*1.12){tick=0;jump(0);continue;}
      for(auto p:a){
        if(values[p]<0)return derive({End::assumption,p});
        if(!values[p]){decide(p);if(!close())goto restart;}
      }
      if(work()>=stop){bytes.clear();return -1;}
      for(int d=0;d<=opt[2]+1;d++){
        bool last=d==opt[2]+1;
        double r=d==0?opt[3]*.01:d==1?0.:-1.;
        for(int x;(x=pick(1,r))>=0;){
          if(!d&&!scan())goto restart;
          choose(x);if(!close())goto restart;
        }
        if(!scan())goto restart;
        int base=level,n=0;
        done.assign(order.size(),false);
        if(last){bytes.clear();save();}
        for(size_t i=0;i<order.size();++i){
          if(!last&&n>=opt[4])break;
          int j=order[i];auto [h,w]=k.goals[j];
          if(values[h]<=0||done[j])continue;
          ++n;
          if(!probe(base,w,r,stop)){promote(i);goto restart;}
          for(size_t u=i+1;u<order.size();++u)done[order[u]]|=values[k.goals[order[u]].second]>0;
          if(last)save();
          jump(base);
        }
      }
      return -1;
      restart: continue;
    }
  }
  void run(){
    for(;;){
      int op=rd();if(!op)return;
      if(op==1){
        if(!sticky)jump(0);
        for(int j=rd();j>0;--j){int g=rd(),p=rd();make(g!=0,p);}
        for(int j=rd();j>0;--j){L h=lit(rd()),w=lit(rd());k.addGoal(h,w);order.push_back(int(order.size()));}
        C clause;
        for(int j=rd();j>0;--j){
          int r=rd();if(r)clause.push_back(lit(r));else{add(clause);clause.clear();}
        }
        assert(clause.empty());
      }else{
        assert(op==2);
        C a,o;
        for(int j=rd();j>0;--j)a.push_back(lit(rd()));
        for(int j=rd();j>0;--j)o.push_back(rd());
        vector<unsigned char> bytes;
        int id=solve(a,o,bytes);
        if(id>=0){
          auto& c=k.get(id);assert(c.size()<INT_MAX/4);
          wr(1);wr(int(4*c.size()));for(L x:c)wr(num(x));
        }else{
          assert(bytes.size()<INT_MAX);wr(0);wr(int(bytes.size()));
          if(!bytes.empty())assert(fwrite(bytes.data(),1,bytes.size(),stdout)==bytes.size());
        }
        assert(fflush(stdout)==0);
      }
    }
  }
};
int main(){Search s;s.run();}
