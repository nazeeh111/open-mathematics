// Cut two separated unions of products. All geometry is in stored points.
// The supplied point tags evaluate the parity condition in emitted coordinates.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using Bits = uint64_t;
using Num = __int128_t;
using Col = vector<int>;
using Graph = vector<Col>;
constexpr int K=9, P=16807;
using Mask = bitset<P>;
using Box = array<int,K>;
using List = vector<Box>;
using Totals = pair<Num,Num>;

string decimal(Num n) {
    if (n < 0) return "-" + decimal(-n);
    if (n < 10) return string(1, char('0'+n));
    return decimal(n/10)+decimal(n%10);
}

struct Hash {
    template<class T> size_t operator()(const T& items) const {
        Bits x=0x3193516bd46a5b7fULL;
        for(int i:items) x = (x ^ (i+7)) * 0x9e3779b97f4a7c15ULL;
        return x ^ (x>>32);
    }
};

struct Group {
    Col points;
    Mask zone, body;
    int odd=0, even=0;
};

Mask central[P];
int width,price,tags[P];
deque<Group> factors;
unordered_map<Col,int,Hash> ids;
int intern(Col set) {
    assert(!set.empty());
    auto [it,ok] = ids.emplace(set,int(factors.size()));
    if (!ok) return it->second;
    factors.emplace_back();
    auto &f=factors.back();
    f.points=std::move(set);
    for (int x:f.points) {
        assert(!f.zone[x]);
        f.zone |= central[x];
        f.body[x]=true;
        f.odd+=tags[x]==2;
        f.even+=tags[x]==1;
    }
    return it->second;
}

void init() {
    for (int x=0;x<P;x++) {
        int tag;
        cin>>tag;
        assert(1<=tag && tag<=3);
        tags[x]=tag;
        int y[243]={},n=1;
        for (int i=1;i<P;i*=7) {
            int v=x/i%7;
            for(int j=0;j<n;j++) {
                y[j+n]=y[j]+i*((v+6)%7);
                y[j+2*n]=y[j]+i*((v+1)%7);
                y[j]+=i*v;
            }
            n*=3;
        }
        for(int t:y)central[x][t]=true;
    }
    int n;
    cin>>width>>n;assert(cin && width>=2&&width<=K);
    for (int i=0;i<n;i++) {
        int s;cin>>s;
        Col pts(s);
        for(int &x:pts)cin>>x;
        assert(cin&&is_sorted(pts.begin(),pts.end()));
        int t=intern(std::move(pts));assert(t==i);
    }
}

List read_list() {
    int n;cin>>n;assert(cin&&n>0);
    List a(n);
    for(Box &r:a)for(int j=0;j<width;j++)cin>>r[j];
    assert(cin);
    return a;
}

Totals weight(const Box &row) {
    Num all=1,plus=1,minus=1;
    for(int i=0;i<width;i++) {
        const Group &g=factors[row[i]];
        all*=g.points.size();plus*=g.even+g.odd;minus*=g.even-g.odd;
    }
    return {all,(plus-minus)/2};
}
Totals total(const List &rows) {
    Num n=0,q=0;
    for(auto &r:rows){auto [x,y]=weight(r);n+=x;q+=y;}
    return {n,q};
}
int outsidePrice=1;
Num score(Totals t){return price*t.first+outsidePrice*t.second;}

bool hit(int a,int b,bool eq) {
    if(a==b)return true;
    if(factors[a].points.size()>factors[b].points.size())swap(a,b);
    const Mask &m=eq?factors[b].body:factors[b].zone;
    for(int x:factors[a].points)if(m[x])return true;
    return false;
}

Graph cross(const List &a,const List &b,bool eq) {
    Graph edges(a.size());
    if(a.empty()||b.empty())return edges;
    using Bitmap=vector<Bits>;
    int q=(int(b.size())+63)>>6;
    vector<vector<Bitmap>> marks(width);
    for(int j=0;j<width;j++) {
        unordered_map<int,Col> right;
        for(int i=0;i<int(b.size());i++)right[b[i][j]].push_back(i);
        marks[j].resize(factors.size());
        for(auto &r:a) {
            auto &h=marks[j][r[j]];
            if(!h.empty())continue;
            h.resize(q);
            for(auto &[u,v]:right)if(hit(r[j],u,eq))
                for(int t:v)h[t/64]|=Bits(1)<<(t%64);
        }
    }
    for(int i=0;i<int(a.size());i++){
        const Bits* w[K];
        for(int j=0;j<width;j++)w[j]=marks[j][a[i][j]].data();
        for(int c=0;c<q;c++){
            Bits z=w[0][c];
            for(int j=1;j<width&&z;j++)z &= w[j][c];
            for(;z;z&=z-1)edges[i].push_back(c*64+countr_zero(z));
        }
    }
    return edges;
}

struct Cut {
    Box same;
    List rest;
    bool meet;
};
Cut split(const Box &x,const Box &y,bool eq) {
    Cut out{x,{},true};
    for(int j=0;j<width;j++) {
        if(x[j]==y[j])continue;
        auto &u=factors[x[j]].points;
        auto &m=eq?factors[y[j]].body:factors[y[j]].zone;
        Col in,ex;
        for(int a:u)(m[a]?in:ex).push_back(a);
        if(in.empty())return {x,{x},false};
        if(!ex.empty()){
            Box r=out.same;
            r[j]=intern(std::move(ex));
            out.rest.push_back(r);
            out.same[j]=intern(std::move(in));
        }
    }
    return out;
}

List subtract(const List &x,const List &y,const Graph &adj,List &common) {
    List result;
    for(int i=0;i<int(x.size());i++) {
        List todo{x[i]};
        for(int j:adj[i]) {
            List work;
            for(auto &r:todo){
                auto s=split(r,y[j],true);
                if(s.meet)common.push_back(s.same);
                work.insert(work.end(),s.rest.begin(),s.rest.end());
            }
            todo.swap(work);
        }
        result.insert(result.end(),todo.begin(),todo.end());
    }
    return result;
}

void difference(List &a,List &b,List &common) {
    unordered_set<Box,Hash> x(a.begin(),a.end()),y(b.begin(),b.end());
    List l,r;
    for(Box &z:a)(y.contains(z)?common:l).push_back(z);
    for(Box &z:b)if(!x.contains(z))r.push_back(z);
    Graph adj=cross(l,r,true);
    Graph back(r.size());
    for(int i=0;i<int(l.size());i++)for(int j:adj[i])back[j].push_back(i);
    List more,check;
    a=subtract(l,r,adj,more);
    b=subtract(r,l,back,check);
    assert(total(more)==total(check));
    common.insert(common.end(),more.begin(),more.end());
}

List combine(List rows) {
    for(int pass=0;pass<5;pass++) {
        auto n=rows.size();
        for(int j=0;j<width;j++){
            unordered_map<Box,int,Hash> idx;
            List next;
            Graph all;
            for(Box z:rows){
                int u=z[j];z[j]=0;
                auto [it,added]=idx.emplace(z,int(next.size()));
                if(added){next.push_back(z);all.emplace_back();}
                all[it->second].push_back(u);
            }
            for(int i=0;i<int(next.size());i++) {
                auto &part=all[i];
                if(part.size()==1){next[i][j]=part[0];continue;}
                Col g;
                for(int t:part) {
                    auto &set=factors[t].points;
                    g.insert(g.end(),set.begin(),set.end());
                }
                sort(g.begin(),g.end());
                next[i][j]=intern(std::move(g));
            }
            rows.swap(next);
        }
        if(n==rows.size())break;
    }
    return rows;
}

struct Arc {int j,rev; Num w;};
struct Move {int a,b; Num v;};

// Dinic's algorithm on the bipartite graph of the two differences.
struct Network {
    vector<vector<Arc>> arcs;
    Col now,dist;
    int s,t;
    Network(int n):arcs(n+2),now(n+2),dist(n+2),s(n),t(n+1){}
    void edge(int i,int j,Num w){
        Arc a{j,int(arcs[j].size()),w},b{i,int(arcs[i].size()),0};
        arcs[i].push_back(a);arcs[j].push_back(b);
    }
    bool levels(){
        fill(dist.begin(),dist.end(),-1);
        Col order{s};
        dist[s]=0;
        for(int k=0;k<int(order.size());k++) {
            int i=order[k];
            for(auto &a:arcs[i])if(a.w && dist[a.j]<0){
                dist[a.j]=dist[i]+1;order.push_back(a.j);
            }
        }
        fill(now.begin(),now.end(),0);
        return dist[t]>=0;
    }
    Num send(int i,Num offer) {
        if(i==t)return offer;
        for(int &k=now[i];k<int(arcs[i].size());k++){
            auto &e=arcs[i][k];
            if(e.w&&dist[e.j]==dist[i]+1) {
                Num p=send(e.j,min(e.w,offer));
                if(p){e.w-=p;arcs[e.j][e.rev].w+=p;return p;}
            }
        }
        return 0;
    }
};

void select(const List &x,const List &y,const Graph &adj,List &result,List &donors,vector<Move> &flows) {
    int n=int(x.size()),m=int(y.size());
    Num inf=1+score(total(x))+score(total(y));
    Network g(n+m);
    for(int i=0;i<n;i++){
        g.edge(g.s,i,score(weight(x[i])));
        for(int j:adj[i])g.edge(i,n+j,inf);
    }
    for(int i=0;i<m;i++)g.edge(n+i,g.t,score(weight(y[i])));
    Num best=inf-1;
    while(g.levels()){
        while(Num sent=g.send(g.s,inf))best-=sent;
    }
    // The complements of vertices reaching the sink in the residual
    // network form the largest source side among all minimum cuts.
    {
        fill(g.dist.begin(),g.dist.end(),1);
        g.dist[g.t]=-1;
        Col order{g.t};
        for(int r=0;r<int(order.size());r++) {
            int i=order[r];
            for(auto &e:g.arcs[i])if(g.arcs[e.j][e.rev].w&&g.dist[e.j]>=0){
                g.dist[e.j]=-1;order.push_back(e.j);
            }
        }
        assert(g.dist[g.s]>=0);
    }
    Num found=0;
    for(int i=0;i<n;i++){
        for(auto &e:g.arcs[i])if(e.j>=n&&e.j<g.s){
            Num v=g.arcs[e.j][e.rev].w;
            if(v)flows.push_back({i,e.j-n,v});
        }
        if(g.dist[i]>=0){result.push_back(x[i]);found+=score(weight(x[i]));}
    }
    for(int i=0;i<m;i++)if(g.dist[n+i]<0){result.push_back(y[i]);donors.push_back(y[i]);found+=score(weight(y[i]));}
    assert(found==best);
}

struct Refine {
    const List &rows;
    using Key=tuple<Num,Num,int>;
    vector<Key> rank;
    vector<List> out;
    Col first;
    List data;
    Refine(const List &x):rows(x),rank(x.size()),out(x.size()){}
    void offer(int i,const Box &y,Num amount) {
        auto s=split(rows[i],y,false);
        assert(s.meet);
        if(s.rest.empty())return;
        auto heuristic=Key(amount-score(weight(s.same)),amount,-int(s.rest.size()));
        if(out[i].empty() || heuristic>rank[i]){
            rank[i]=heuristic;
            out[i]={s.same};
            out[i].insert(out[i].end(),s.rest.begin(),s.rest.end());
        }
    }
    void load(){
        for(int i=0;i<int(rows.size());i++){
            first.push_back(int(data.size()));
            if(out[i].empty())data.push_back(rows[i]);
            else data.insert(data.end(),out[i].begin(),out[i].end());
        }
        first.push_back(int(data.size()));
    }
};
bool refine(List &a,List &b,Graph &adj,List &common,List &fixed,const vector<Move>&flows) {
    Refine x(a),y(b);
    for(auto [i,j,w]:flows){
        x.offer(i,b[j],w);y.offer(j,a[i],w);
    }
    x.load();y.load();
    if(a.size()==x.data.size()&&b.size()==y.data.size())return false;
    Graph sub(x.data.size());Col used(y.data.size(),-1);
    for(int i=0;i<int(a.size());i++)for(int j:adj[i]){
        for(int u=x.first[i];u<x.first[i+1];u++)for(int v=y.first[j];v<y.first[j+1];v++){
            int h=0;
            for(;h<width;h++)if(!hit(x.data[u][h],y.data[v][h],false))break;
            if(h==width){sub[u].push_back(v);used[v]=0;}
        }
    }
    a.clear();b.clear();adj.clear();
    for(int i=0;i<int(sub.size());i++)if(sub[i].empty())common.push_back(x.data[i]);
    for(int i=0;i<int(used.size());i++)if(used[i]<0){common.push_back(y.data[i]);fixed.push_back(y.data[i]);}
    for(int i=0;i<int(used.size());i++)if(used[i]>=0){
        used[i]=int(b.size());b.push_back(y.data[i]);
    }
    for(int i=0;i<int(sub.size());i++)if(!sub[i].empty()){
        for(int &j:sub[i])j=used[j];
        a.push_back(x.data[i]);adj.push_back(std::move(sub[i]));
    }
    return true;
}

void save(const string &base,int step,List data,Totals expected){
    string path=base+"."+to_string(step)+".cut",pending=path+".tmp";
    auto raw=data.size();
    data=combine(std::move(data));assert(total(data)==expected);
    Col present;
    Col translate(factors.size(),-1);
    for(Box &r:data)for(int j=0;j<width;j++)if(translate[r[j]]<0){
        translate[r[j]]=int(present.size());present.push_back(r[j]);
    }
    ofstream out(pending);
    out<<present.size()<<' '<<data.size()<<' '<<width<<'\n';
    for(int f:present){
        auto &set=factors[f].points;
        out<<set.size();
        for(int p:set)out<<' '<<p;
        out<<'\n';
    }
    for(auto &r:data)for(int j=0;j<width;j++)out<<translate[r[j]]<<(j+1==width?'\n':' ');
    out.close();assert(out.good());
    if(rename(pending.c_str(),path.c_str()))throw runtime_error("output rename");
    cout<<"compact "<<raw<<" "<<data.size()<<" "<<present.size()<<endl;
}

List compatible(const List &a,const List &against,size_t cap) {
    if(against.empty())return a;
    Graph adj=cross(a,against,false);
    List rest;
    for(int i=0;i<int(a.size());i++) {
        if(adj[i].empty()){rest.push_back(a[i]);continue;}
        List pending{a[i]};
        for(int j:adj[i]){
            List next;
            for(Box &u:pending){
                auto t=split(u,against[j],false);
                next.insert(next.end(),t.rest.begin(),t.rest.end());
            }
            pending.swap(next);
            if(pending.empty())break;
            if(pending.size()+rest.size()>cap)throw length_error("too many fragments");
        }
        rest.insert(rest.end(),pending.begin(),pending.end());
    }
    return combine(std::move(rest));
}

// Use a *single* active group for all occurrences of a factor, or
// refine its control by a small number of other labels. A bipartite
// network chooses the best combination of old and reflected points.
int flip[P];
// Every state is a disjoint union of contexts carrying the same
// factor in the target column. Products in the contexts remain
// fixed during the cut.
struct State {
    int f;
    Col rest;
    Col use;
    int off;
    Num bulk=0, clean=0, signed_n=0;
    Num value(int x)const{
        return price*bulk+(tags[x]==1?(clean-signed_n)/2:tags[x]==2?(clean+signed_n)/2:0);
    }
    void add(const Box&r,int target){
        Num j=1,c=1,s=1;
        for(int i=0;i<width;i++)if(i!=target){
            auto &y=factors[r[i]];
            j*=int(y.points.size());c*=y.even+y.odd;s*=y.even-y.odd;
        }
        bulk+=j;clean+=c;signed_n+=s;
    }
};

using Marks=vector<Bits>;
vector<State> states;
vector<Col> guards;
void wire(const List &a,const Col &owner,int target) {
    int n=int(a.size()),size=int(states.size()),q=(n+63)/64;
    vector<Marks> visible(size,Marks(q));
    vector<vector<Marks>> where(width);
    vector<Col> seq(width);
    for(int j=0;j<width;j++)if(j!=target){
        Col map(factors.size(),-1),entries;
        for(auto &r:a) {
            int u=r[j];
            if(map[u]<0){map[u]=entries.size();entries.push_back(u);}
            seq[j].push_back(map[u]);
        }
        Graph pos(entries.size());
        for(int i=0;i<n;i++)pos[seq[j][i]].push_back(i);
        where[j].resize(entries.size(),Marks(q));
        for(int e=0;e<int(entries.size());e++){
            auto &hitmask=where[j][e];
            for(int f=0;f<int(entries.size());f++)if(hit(entries[e],entries[f],false))
                for(int k:pos[f])hitmask[k>>6]|=Bits(1)<<(k&63);
        }
    }
    for(int i=0;i<n;i++){
        auto &v=visible[owner[i]];int num=0;
        const Bits* ptr[K];
        for(int j=0;j<width;j++)if(j!=target)ptr[num++]=where[j][seq[j][i]].data();
        for(int t=0;t<q;t++){
            Bits h=ptr[0][t];
            for(int j=1;j<num&&h;j++)h &= ptr[j][t];
            v[t]|=h;
        }
    }
    guards.assign(size,{});
    Col seen(size,-1);
    uint64_t count=0;
    for(int i=0;i<size;i++){
        for(int t=0;t<q;t++){
            for(Bits b=visible[i][t];b;b&=b-1){
                int j=owner[(t<<6)+countr_zero(b)];
                if(seen[j]!=i){seen[j]=i;guards[i].push_back(j);}
            }
        }
        count+=guards[i].size();
    }
    cerr<<"guards "<<count<<endl;
}

List optimize(const List &a,int target,int control,size_t cap){
    states.clear();Col owner;
    unordered_map<Bits,int> index;
    for(auto &r:a){
        int f=r[target];
        Bits code=(Bits(f)<<32)|(control<0?0:r[control]+1);
        auto [it,ok]=index.emplace(code,states.size());
        if(ok){
            states.emplace_back();auto &x=states.back();x.f=f;
            auto &g=factors[f];for(int y:g.points)
                (g.body[flip[y]]?x.rest:x.use).push_back(y);
        }
        int s=it->second;states[s].add(r,target);owner.push_back(s);
    }
    int v=0;Col domain,label(P,-1);
    for(auto &s:states){
        s.off=v; v+=s.use.size();
        for(int x:s.use)if(label[x]<0){label[x]=domain.size();domain.push_back(x);}
    }
    if(v==0||v>int(cap)||uint64_t(states.size())*a.size()>360000000){
        cerr<<"skip "<<v<<" atoms"<<endl;return a;}
    cerr<<"target "<<target<<" by "<<control<<" groups "<<states.size()<<" nodes "<<v<<" active "<<domain.size()<<endl;
    wire(a,owner,target);
    Graph near(P);
    for(int x:domain)for(int y:domain)if(central[x][flip[y]])near[x].push_back(y);
    auto orig=total(a);Num inf=2*score(orig)+1,base=0;
    Network g(2*v);
    for(auto &s:states)for(int j=0;j<int(s.use.size());j++){
        int x=s.use[j];int a=s.off+j;
        auto p=s.value(x),q=s.value(flip[x]);
        g.edge(g.s,a,p);g.edge(v+a,g.t,q);base+=q;
    }
    size_t edges=0;
    Col loc(P,-1);
    for(int i=0;i<int(states.size());i++){
        auto &l=states[i];
        for(int j=0;j<int(l.use.size());j++)loc[l.use[j]]=l.off+j;
        for(int h:guards[i]){
            auto &r=states[h];
            for(int t=0;t<int(r.use.size());t++){
                int y=r.use[t];
                for(int x:near[y])if(loc[x]>=0){
                    if(++edges>4200000){cerr<<"edge cap"<<endl;return a;}
                    g.edge(loc[x],v+r.off+t,inf);
                }
            }
        }
        for(int x:l.use)loc[x]=-1;
    }
    cerr<<"edges "<<edges<<endl;
    // The initial reference solution takes the entire left side.
    while(g.levels())while(Num w=g.send(g.s,inf))base-=w;
    cerr<<"flow delta "<<decimal(base)<<endl;
    assert(base>=0);
    if(!base)return a;
    fill(g.dist.begin(),g.dist.end(),0);
    g.dist[g.t]=1;Col queue{g.t};
    for(int k=0;k<int(queue.size());k++){
        int i=queue[k];
        for(auto &e:g.arcs[i])if(!g.dist[e.j]&&g.arcs[e.j][e.rev].w){
            g.dist[e.j]=1;queue.push_back(e.j);
        }
    }
    assert(!g.dist[g.s]);
    Col table;
    int changed=0;
    for(auto &s:states){
        Col chosen=s.rest;
        for(int j=0;j<int(s.use.size());j++){
            int x=s.use[j];
            if(!g.dist[s.off+j])chosen.push_back(x);
            if(g.dist[v+s.off+j])chosen.push_back(flip[x]);
        }
        sort(chosen.begin(),chosen.end());
        table.push_back(chosen.empty()?-1:intern(std::move(chosen)));
        if(table.back()!=s.f)++changed;
    }
    List result;
    for(int i=0;i<int(a.size());i++)if(table[owner[i]]>=0){
        Box r=a[i];r[target]=table[owner[i]];result.push_back(r);
    }
    auto t=total(result);
    assert(score(t)==score(orig)+base);
    cerr<<"new labels "<<changed<<" delta J "<<decimal(t.first-orig.first)
        <<" Q "<<decimal(t.second-orig.second)<<endl;
    return result;
}

int columnCuts(int argc,char **argv){
  assert(argc>=5);
  string name=argv[1];price=stoi(argv[2]);int cap=stoi(argv[3]);
  init();List a=read_list();
  for(int i=0;i<P;i++){
    int y=0;for(int h=1,j=0;h<P;h*=7,j++)y+=h*((11-(i/h%7)-(j%2)*4)%7);
    flip[i]=y;
  }
  for(int i=0;i<P;i++)assert(flip[flip[i]]==i);
  Totals in=total(a);
  for(int j=4;j<argc;j++){
    int s=stoi(argv[j]),k=s%10,c=s/10-1;
    assert(k>=0&&k<width&&c<width&&k!=c);
    List b=optimize(a,k,c,cap);
    Totals now=total(b);
    cout<<k<<" by "<<c<<" rows "<<b.size()<<" gain "<<decimal(now.first-in.first)
        <<" "<<decimal(now.second-in.second)<<endl;
    if(score(now)>score(in)){
       save(name,j-4,b,now);
       a=std::move(b);in=now;
    }
  }
  save(name,argc-4,a,in);
  return 0;
}

int main(int argc,char **argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc>1&&string(argv[1])=="--columns")return columnCuts(argc-1,argv+1);
    bool skipFill = argc > 1 && string(argv[1]) == "--skip-fill";
    if(skipFill) { --argc; ++argv; }
    assert(argc==6||argc==7);
    string base=argv[1];
    int depth=stoi(argv[2]),max_rows=stoi(argv[4]),max_flow=stoi(argv[5]);
    price=stoi(argv[3]);
    if(argc==7)outsidePrice=stoi(argv[6]);
    assert(outsidePrice>0&&price>0);
    init();
    List a=read_list(),b=read_list(),common;
    Totals start=total(a),alt=total(b);
    Num prev=0;
    List original=a,other=b,fixed,last;
    Totals oldval{};int it=0;
    difference(a,b,common);
    cout<<"intersection "<<common.size()<<" remaining "<<a.size()<<" "<<b.size()<<endl;
    Graph adj=cross(a,b,false);
    for(int d=0;d<=depth;d++){
        size_t edges=0;
        for(auto &v:adj)edges+=v.size();
        cout<<"graph "<<d<<" "<<a.size()<<" "<<b.size()<<" "<<edges<<endl;
        vector<Move> flows;
        List result=common;
        List donors=fixed;
        select(a,b,adj,result,donors,flows);
        Totals best=total(result);
        Num t=score(best);
        assert(t>=prev&&t>=score(start)&&t>=score(alt));
        cout<<"step "<<d<<" "<<flows.size()<<" "<<decimal(best.first)<<" "<<decimal(best.second)
            <<" delta "<<decimal(best.first-start.first)<<" "<<decimal(best.second-start.second)<<endl;
        if(t>prev){save(base,d,std::move(result),best);prev=t;oldval=best;last=std::move(donors);it=d;}
        if(d==depth||max(a.size(),b.size())>size_t(max_rows)||flows.size()>size_t(max_flow))break;
        if(!refine(a,b,adj,common,fixed,flows))break;
    }
    if(skipFill)return 0;
    // Hold the donors fixed and admit every original word avoiding them.
    // Next do the same for the donor population relative to retained originals.
    try {
        auto clean=combine(std::move(last));
        cout<<"donors "<<clean.size()<<" "<<decimal(total(clean).first)<<endl;
        auto kept=compatible(original,clean,max_rows*3);
        auto otherKept=compatible(other,kept,max_rows*3);
        cout<<"compatible "<<kept.size()<<" "<<otherKept.size()<<endl;
        kept.insert(kept.end(),otherKept.begin(),otherKept.end());
        auto improved=total(kept);
        assert(improved.first>=oldval.first&&improved.second>=oldval.second&&
               improved.first-improved.second>=oldval.first-oldval.second);
        cout<<"restored "<<decimal(improved.first-oldval.first)<<" "<<decimal(improved.second-oldval.second)<<" delta "<<decimal(improved.first-start.first)<<" "<<decimal(improved.second-start.second)<<endl;
        save(base,it+1,std::move(kept),improved);
    } catch(const length_error &){
        cout<<"refinement cap"<<endl;
    }
}
