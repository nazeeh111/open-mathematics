// Terminal tests for the modified boundary counts. The forward recurrence
// uses Atashbar's small-domain keys and the graph is built once for all
// cost budgets. Failed tests are subdivided by their last actions.
// Requires C++20 with signed 128-bit arithmetic. Keep assertions enabled.
#include "bridge-core.hpp"

// The tests use 2*4^|T| times the local envelope. For seven free
// labels the only extra term is at the empty free subset.
using Int=std::int64_t;
using Wide=__int128;
constexpr int popLimit[]={1,4,21,96,442,2027,9296,42628,195472};
int loss(int j) {
    if(j<=148) return 8725;
    if(j<=215) return 6544;
    if(j<=226) return 4259;
    if(j<=230) return 3155;
    return 1654;
}
struct View {int k; vector<int> left, right;};
vector<View> views;
void arrange() {
    views.clear();
    for(int r=1;r<=full;r++){
        int k=card(r);
        if(k>4 || (width<8 && k!=4))continue;
        View v{k,{},{}};
        for(int i=0;i<=full;i++){
            if(!(i&r))v.right.push_back(i);
            if(!(i&~r))v.left.push_back(i);
        }
        views.push_back(std::move(v));
    }
}
int rowwt(int row,int k){
    if(k!=4)return 2;
    if(card(row)==1)return 4;
    if(card(row)==3)return 1;
    return 2;
}
std::uint64_t calls=0, matrices=0;
bool band(const Values&v,int code,int cost,int maxCount,int bump){
    ++calls;
    Int z[256]{},norm=0,premium=0;
    const Int bound=Int(popLimit[width])<<(2*width+2);
    for(int t=0;t<=full;t++){
        int h=v.u[member[code][full^t]];
        assert(0<=h&&h<=4096);
        int q=2*h*h;
        if(width==7&&t==0&&cost<=37){
            assert(h<=81);
            q=2*(h+13)*(h+13);
        }
        if(width==8){
            if(!t){
                int j=min(h,maxCount);
                q=2*268*268-248*248+j*j-2*loss(j);
            }else if(card(t)==1){
                h=min(h,81);
                if(member[code][t]==t)h+=min(bump,(5*max(0,h-1)+11)/12);
                q=2*h*h;
            }
        }
        Int value=Int(q)<<(2*card(t));
        assert(value>=0 && value<(1<<21));
        z[t]=value;
        norm+=value*value;
        if(card(t)>0&&card(t)<=width-3)premium+=value*value;
    }
    if(norm+premium<=bound)return true;
    if(width<8&&norm>bound)return false;
    for(const auto&m:views){
        if(m.k!=4&&norm<=bound)continue;
        Int a=0;
        for(int r:m.left){
            Int row=0;
            for(int c:m.right)row+=z[r+c]*z[r+c];
            a+=rowwt(r,m.k)*row;
        }
        if(a<=2*bound)continue;
        ++matrices;
        Wide total=0;
        for(int r:m.left)for(int s:m.left)if(r<=s){
            Int dot=0;
            for(int c:m.right)dot+=z[r+c]*z[s+c];
            total+=Wide(dot)*dot*rowwt(r,m.k)*rowwt(s,m.k)*(r==s?1:2);
        }
        if(total>Wide(4)*bound*bound)return false;
    }
    return true;
}

bool passes(const Values&v,int code,int cost){
    if(width<8)return band(v,code,cost,0,0);
    // For J>215 the cap on b drops from 30 to 20, then 15, then 8.
    int top=v.u[255];
    return band(v,code,cost,215,13)
        && (top<=215 || band(v,code,cost,226,9))
        && (top<=226 || band(v,code,cost,230,7))
        && (top<=230 || band(v,code,cost,236,4));
}

int header(const Key&k){return Byte(k[0])+256*Byte(k[1]);}
void select_width(int d) {
    width=d;full=(1<<d)-1;
    for(auto &bucket:cache)vector<Action>().swap(bucket);
    arrange();
}
Key start_key(){
    Key k("\1\10\0\1\0",5);
    k[0]=(1+(1<<width))&255;
    k[1]=width;
    return k;
}

unordered_map<U,int> trimmed[9];
void small(){
    for(int d=5;d<=7;d++){
        select_width(d);
        int prior=0;
        level[0][start_key()].u[full]=1;
        for(int t=0;t<=d*(d-1);t++){
            int best=0;
            for(auto&[k,v]:level[t]){
                int c=header(k);
                close(c);finish(c,k,v);
                assert(passes(v,c,t));
                best=max(best,int(v.u[full]));
                if(t+2>d*(d-1))continue;
                for(const auto&e:actions(c)){
                    if(t+e.units>d*(d-1)||!advance(k,e))continue;
                    auto&next=level[t+e.units][dst];
                    for(auto&p:e.plans){
                        int score=0;
                        for(int j=0;j<p.num;j++)score+=v.u[p.src[j]];
                        assert(score<=65535);
                        next.u[p.dst]=max(score,int(next.u[p.dst]));
                    }
                }
            }
            prior=max(prior,best);
            printf("small %d %d %zu %d %d\n",d,t,level[t].size(),best,prior);fflush(stdout);
            if(d==5)assert(prior<=20);
            if(d==6)assert(prior<=48);
            if(d==6&&t<=20)assert(prior<=30);
            if(d==6&&t<=14)assert(prior<=20);
            if(d==6&&t<=10)assert(prior<=15);
            if(d==6&&t<=6)assert(prior<=8);
            if(d==7&&t<=37)assert(prior<=81);
            if(d==7)assert(prior<=96);
            if((d==5&&t==18)||(d==6&&t==26)||(d==7&&t==37))trimmed[d]=limits[d];
            Table().swap(level[t]);
        }
    }
}

// Cost budgets. Arcs are generated once, when their source first appears.
// A signature has a fixed final layer size, also the cost of every incoming arc.
constexpr int LIMIT=54;
struct Link {int index, action;};
struct Vertex {
    Key key;
    int code, birth=LIMIT+1;
    vector<Link> in;
    vector<int> coords;
    Values raw{};
    vector<uint16_t> archive;
    bool changed[LIMIT+1]{};
};
vector<Vertex> graph;
unordered_map<Key,int> names8;
vector<int> starts[LIMIT+1];
int get(const Key&key,int t){
    auto [it,fresh]=names8.try_emplace(key,int(graph.size()));
    if(fresh){
        graph.emplace_back();
        auto&n=graph.back();
        n.key=key;n.code=header(key);
        close(n.code);
        for(int m=1;m<256;m++)
            if(card(m)>=5&&member[n.code][m]==m)n.coords.push_back(m);
        assert(!n.coords.empty()&&n.coords.back()==255);
    }
    int id=it->second;
    if(graph[id].birth>t){
        graph[id].birth=t;
        starts[t].push_back(id);
    }
    return id;
}
void graphs(){
    select_width(8);
    assert(get(start_key(),0)==0);
    graph[0].raw.u[255]=1;
    uint64_t arcs=0,tried=0;
    for(int t=0;t<=LIMIT;t++){
        int born=0;
        for(int i:starts[t]){
            if(graph[i].birth!=t)continue;
            ++born;
            int c=graph[i].code;
            const auto&h=actions(c);
            for(int j=0;j<int(h.size());j++){
                const auto&e=h[j];
                if(t+e.units>LIMIT)continue;
                ++tried;
                if(!advance(graph[i].key,e))continue;
                ++arcs;
                int k=get(dst,t+e.units);
                assert((graph[k].code>>8)==e.units);
                graph[k].in.push_back({i,j});
            }
        }
        printf("index %d %d %zu %llu %llu\n",t,born,graph.size(),
              (unsigned long long)tried,(unsigned long long)arcs);
        fflush(stdout);
    }
    for(auto&x:graph){
        x.archive.reserve(x.coords.size()*(LIMIT-x.birth+1));
        x.in.shrink_to_fit();
    }
    names8.clear();
}
static bool singleton(int c){
    for(int j=1;j<=128;j*=2)if(member[c][j]==j)return true;
    return false;
}
void build(){
    // 'raw' remembers maxima before imposing any of the upper limits.
    // Each unchanged input has already made the same contribution.
    vector<Values> ring[9];
    for(auto&r:ring)r.resize(graph.size());
    long long steps=0;
    for(int t=0;t<=LIMIT;t++){
        int top=0,used=0,changes=0;
        for(int id=0;id<int(graph.size());id++){
            auto&n=graph[id];
            if(n.birth>t)continue;
            ++used;
            int s=t-(n.code>>8);
            bool newvalue=t==n.birth;
            for(Link k:n.in){
                const auto&g=graph[k.index];
                if(s<g.birth||!g.changed[s])continue;
                ++steps;
                const Values&u=ring[s%9][k.index];
                const auto&op=cache[g.code][k.action];
                for(const Plan&p:op.plans){
                    int val=0;
                    for(int j=0;j<p.num;j++)val+=u.u[p.src[j]];
                    assert(val<=65535);
                    if(n.raw.u[p.dst]<val){
                        n.raw.u[p.dst]=val;
                        newvalue=true;
                    }
                }
            }
            auto&v=ring[t%9][id];
            const auto&prev=ring[(t+8)%9][id];
            if(newvalue){
                v=n.raw;
                finish(n.code,n.key,v);
                bool changed=t==n.birth;
                for(int r:n.coords){
                    assert(t==n.birth||v.u[r]>=prev.u[r]);
                    changed|=v.u[r]!=prev.u[r];
                }
                n.changed[t]=changed;
                changes+=changed;
            }else v=prev;
            for(int d:n.coords)n.archive.push_back(v.u[d]);
            top=max(top,int(v.u[255]));
        }
        printf("forward %d %d %d %d %lld\n",t,used,changes,top,steps);fflush(stdout);
    }
}

// Small coordinates are fixed by the key. Actions use closed domains.
void prepare_small(){
 for(auto&n:graph){
    n.raw=Values{};
    for(int i=2;i<int(n.key.size());i+=3)n.raw.u[Byte(n.key[i])]=Byte(n.key[i+1]);
    for(int j=1;j<256;j*=2)for(int k=0;k<256;k++)if(k&j)n.raw.u[k]+=n.raw.u[k^j];
 }
}
Values read_v(int id,int t){
    const auto&n=graph[id];
    assert(n.birth<=t&&t<=LIMIT);
    Values result=n.raw;
    int off=(t-n.birth)*int(n.coords.size());
    for(int d:n.coords)result.u[d]=n.archive[off++];
    return result;
}

struct Step {
    const Action* action;
    Values cap;
};
vector<Step> suffix;
int dest,maxdepth;
long long splitcount,visits,boxes,base,failures;
vector<Values> passed,failed;
bool dominates(const Values&x,const Values&y){
    if(x.u[255]<y.u[255])return false;
    for(int d:graph[dest].coords)if(x.u[d]<y.u[d])return false;
    return true;
}
Values apply_step(const Action&e,const Values&u,Values dstcap){
    for(const Plan&p:e.plans){
        int h=0;
        for(int i=0;i<p.num;++i)h+=u.u[p.src[i]];
        if(h<dstcap.u[p.dst])dstcap.u[p.dst]=h;
    }
    return dstcap;
}
// Every comparison at this terminal key is monotone. A positive
// result at a larger vector certifies a smaller one. A negative
// result never eliminates a candidate.
bool test(Values v){
    for(auto i=suffix.rbegin();i!=suffix.rend();++i)v=apply_step(*i->action,v,i->cap);
    ++boxes;
    for(const auto&h:passed)if(dominates(h,v))return true;
    for(const auto&h:failed)if(dominates(v,h))return false;
    bool ok=passes(v,graph[dest].code,LIMIT);
    vector<Values>&tab=ok?passed:failed;
    for(int i=int(tab.size())-1;i>=0;i--)if(ok?dominates(v,tab[i]):dominates(tab[i],v)){
        swap(tab[i],tab.back());tab.pop_back();
    }
    tab.push_back(v);
    return ok;
}

// A row is one incoming edge and its image in the closed large
// coordinates. Each group of edges is bounded by the coordinate
// maxima over that group. Cells subdivide such groups in place.
struct Row {
    int parent;
    Byte h[50];
};
struct Cell {
    int lo=0,hi=0,kid=0;
    Byte h[50]{};
};
struct Index {
    vector<Row> parents;
    deque<Cell> cells;
    vector<Values> cover;
};
long long reused=0,seeds=0;
unordered_map<int,Index> tables;

bool covers(const Values&a,const Values&b,const Vertex&n){
    if(a.u[255]<b.u[255])return false;
    for(int d:n.coords)if(a.u[d]<b.u[d])return false;
    return true;
}
void retain(Index&tree,const Vertex&n,const Values&v){
    auto&tab=tree.cover;
    for(const auto&w:tab)if(covers(w,v,n))return;
    for(int j=int(tab.size())-1;j>=0;j--){
        if(covers(v,tab[j],n)){
            swap(tab[j],tab.back());tab.pop_back();
        }
    }
    tab.push_back(v);
}

const vector<Values>& prove(int id,int t);
void separate(Index&tree,const Vertex&n,Cell&b,const Values&up,int s){
    const int len=n.coords.size();
    auto&rows=tree.parents;
    if(!b.kid){
        Byte l[50],h[50];
        fill_n(l,len,255);fill_n(h,len,0);
        for(int i=b.lo;i<b.hi;i++)for(int k=0;k<len;k++){
            l[k]=min(l[k],rows[i].h[k]);h[k]=max(h[k],rows[i].h[k]);
        }
        int gain=0,col=-1;
        for(int k=0;k<len;k++){
            int price=(h[k]-l[k])<<(8-card(n.coords[k]));
            if(price>gain)gain=price,col=k;
        }
        if(col==-1)b.kid=-1;
        else{
            int mid=(l[col]+h[col])/2;
            b.kid=tree.cells.size();
            tree.cells.emplace_back();tree.cells.emplace_back();
            Cell&lo=tree.cells[b.kid];Cell&hi=tree.cells[b.kid+1];
            int j=b.lo;
            for(int i=b.lo;i<b.hi;i++){
                bool low=rows[i].h[col]<=mid;
                Cell&z=low?lo:hi;
                for(int k=0;k<len;k++)z.h[k]=max(z.h[k],rows[i].h[k]);
                if(low){swap(rows[i],rows[j]);++j;}
            }
            assert(b.lo<j&&j<b.hi);
            lo.lo=b.lo;lo.hi=j;hi.lo=j;hi.hi=b.hi;
        }
    }
    if(b.kid>0){
        for(int i=b.kid;i<=b.kid+1;i++){
            auto&z=tree.cells[i];
            Values v=up;
            for(int k=0;k<len;k++)v.u[n.coords[k]]=z.h[k];
            if(test(v))retain(tree,n,v);
            else separate(tree,n,z,up,s);
        }
        return;
    }
    for(int i=b.lo;i<b.hi;i++){
        auto a=n.in[rows[i].parent];
        auto&g=graph[a.index];
        const auto&e=cache[g.code][a.action];
        suffix.push_back({&e,up});
        const auto&list=prove(a.index,s);
        suffix.pop_back();
        for(auto&v:list)retain(tree,n,apply_step(e,v,up));
    }
}
// Return a list covering this node's histories, with all its
// elements certified under the present suffix. An earlier list
// may be reused only if every member passes under this suffix.
const vector<Values>& prove(int id,int t){
    ++splitcount;maxdepth=max(maxdepth,int(suffix.size()));
    const auto&n=graph[id];
    int s=t-(n.code>>8);
    auto [it,fresh]=tables.try_emplace((LIMIT+1)*id+t);
    auto&tree=it->second;
    if(!fresh){
        bool ok=true;
        for(const auto&w:tree.cover)if(!test(w)){ok=false;break;}
        if(ok){++reused;return tree.cover;}
        tree.cover.clear();
    }
    auto up=read_v(id,t);
    if(id==0){
        Values v{};for(auto&x:v.u)x=1;
        ++base;
        assert(test(v));retain(tree,n,v);
    }
    if(fresh){
        assert(n.coords.size()<=50);
        auto&rows=tree.parents;
        rows.reserve(n.in.size());
        for(int j=0;j<int(n.in.size());j++){
            Link a=n.in[j];
            const auto&g=graph[a.index];
            if(s<g.birth)continue;
            const auto&e=cache[g.code][a.action];
            assert(e.units==t-s&&e.groups==unsigned(n.code));
            ++visits;
            auto z=apply_step(e,read_v(a.index,s),up);
            Row w{};w.parent=j;
            int k=0;
            for(int d:n.coords){
                assert(z.u[d]<256);
                w.h[k++]=Byte(z.u[d]);
            }
            rows.push_back(w);
        }
        if(!rows.empty()){
            Cell&root=tree.cells.emplace_back();
            root.hi=rows.size();
        }
        rows.shrink_to_fit();
        seeds+=rows.size();
    }
    if(!tree.cells.empty())separate(tree,n,tree.cells[0],up,s);
    else assert(!id);
    assert(!tree.cover.empty());
    return tree.cover;
}
// Apply the stronger proper-domain limits only to terminal histories
// with a partial matching of failures. The keys of internal vertices
// still represent all permitted prefixes.
void trim_ends(){
    for(int d=5;d<=7;d++)limits[d].swap(trimmed[d]);
    for(int i=0;i<int(graph.size());i++){
        auto&n=graph[i];
        if(!singleton(n.code))continue;
        auto v=read_v(i,LIMIT);
        finish(n.code,n.key,v);
        int off=(LIMIT-n.birth)*int(n.coords.size());
        for(int d:n.coords)n.archive.at(off++)=v.u[d];
    }
}

void refine(){
    prepare_small();trim_ends();
    set<int> done;
    for(auto&n:graph){
        if(!done.insert(n.code).second)continue;
        auto&ops=cache[n.code];
        for(auto&e:ops)for(auto&p:e.plans)for(int k=0;k<p.num;k++)
            p.src[k]=member[n.code][p.src[k]];
    }
    int tested=0;
    for(dest=0;dest<int(graph.size());dest++){
        auto&h=graph[dest];
        if(!singleton(h.code))continue;
        ++tested;
        auto v=read_v(dest,LIMIT);
        if(passes(v,h.code,LIMIT))continue;
        ++failures;
        passed.clear();failed.clear();
        auto&list=prove(dest,LIMIT);
        for(auto&z:list)assert(test(z));
        if(failures%20==1){
            printf("refined %lld splits %lld arcs %lld tests %llu\n",
                   failures,splitcount,visits,(unsigned long long)calls);
            fflush(stdout);
        }
        // No recursive call can use a prefix with the entire budget.
        auto k=(LIMIT+1)*dest+LIMIT;
        seeds-=tables.at(k).parents.size();
        tables.erase(k);
        // Release optional cache entries if the retained rows grow large.
        if(seeds>4000000||tables.size()>30000){tables.clear();seeds=0;}
    }
    printf("terminal %d roots %lld splits %lld arcs %lld boxes %lld base %lld max depth %d\n",tested,failures,splitcount,visits,boxes,base,maxdepth);
    printf("covers reused %lld\n",reused);
    printf("total tests %llu matrices %llu\n",(unsigned long long)calls,(unsigned long long)matrices);
    puts("all comparisons verified");
}

int main(){
    small();
    graphs();
    build();
    refine();
    return 0;
}
