#include "fixed-xor-graph.hpp"
#include <queue>
#include <set>
using namespace fixedxor;
using Weights=std::vector<std::pair<int,int>>;
struct Node{int upper,id,mask,handle; bool fixedNext; Weights weights;};
struct Less{bool operator()(const Node &a,const Node &b) const {
    return a.upper<b.upper || (a.upper==b.upper && a.handle>b.handle);
}};
struct Six{
    int other,freeMask,threshold,record=268,peak=0,start=-1;
    Bound initial{};
    std::vector<bool> allowed;
    long long cap,queueCap,edges=0,expanded=0,tested=0;
    std::vector<Row> perms;
    std::vector<int> code,lookup,finish,swapFree;
    std::array<std::vector<int>,43> layers;
    std::vector<Bound> plain,upper;
    std::vector<std::vector<Edge>> prev;
    std::vector<bool> built;
    std::vector<std::map<std::pair<Weights,bool>,std::vector<int>>> seen;
    std::priority_queue<Node,std::vector<Node>,Less> heap;
    std::vector<std::pair<int,int>> history;
    Six(int difference,int floor,long long budget,long long maxQueue,int prefix=-1,int pin=-1):
        other(difference),freeMask(1|(1<<difference)),threshold(floor),cap(budget),queueCap(maxQueue),lookup(1<<24,-1) {
        assert(difference>=1 && difference<=7);
        Row p{0,1,2,3,4,5,6,7};
        do{
            int id=perms.size(),key=Graph::code(p),h=0;
            for(int i=1;i<8;++i)if(i!=other)h+=i^p[i];
            perms.push_back(p);code.push_back(key);lookup[key]=id;layers[h].push_back(id);
        }while(std::next_permutation(p.begin(),p.end()));
        auto n=perms.size();plain.resize(n);upper.resize(n);prev.resize(n);built.resize(n);seen.resize(n);
        allowed.assign(n,true); initial.fill(1);
        if(prefix<0) for(auto &b:plain)b.fill(1);
        else {
            assert(prefix<=7);
            Row anchor;
            for (int i=0;i<8;++i) anchor[i]=i^prefix;
            start=lookup[Graph::code(anchor)];
            for(int t=0;t<prefix;++t){
                int delta=t^(t+1);
                for(int i=0;i<8;++i)if(i<(i^delta)){
                    Bound next;int x=(1<<i)|(1<<(i^delta));
                    for(int s=0;s<256;++s)next[s]=update(initial,s,x);
                    initial=next;
                }
            }
            plain[start]=initial;
            for(int u=0;u<(int)n;++u)for(int i=0;i<8;++i)
                if((i^perms[u][i])<prefix)allowed[u]=false;
        }
        if(pin>=0) for(int u=0;u<(int)n;++u) if(perms[u][0]!=pin) {allowed[u]=false;plain[u].fill(0);}
        for(const Row &r:perms){Row q=r;std::swap(q[0],q[other]);swapFree.push_back(lookup[Graph::code(q)]);}
        for(const auto &layer:layers){
            // At most one pure free/free swap at this fixed-rank height.
            for(int u:layer)if(allowed[u])for(int s=0;s<256;++s){
                unsigned b=std::max<unsigned>(plain[u][s],update(plain[swapFree[u]],s,freeMask));
                assert(b<65536);upper[u][s]=b;
            }
            for(int u:layer){
                if(!allowed[u] || !upper[u][255])continue;
                bool terminal=true;
                adjacent(u,true,[&](int v,int support){
                    if(support==freeMask || !allowed[v])return;
                    ++edges;
                    if(!(support&freeMask))terminal=false;
                    const Bound &source=(support&freeMask)?upper[u]:plain[u];
                    for(int s=0;s<256;++s){
                        unsigned value=update(source,s,support);assert(value<65536);
                        plain[v][s]=std::max<unsigned>(plain[v][s],value);
                    }
                });
                if(terminal){
                    // Simultaneous XOR translation by the difference exchanges the free men.
                    Row q;for(int i=0;i<8;++i)q[i^other]=perms[u][i]^other;
                    if(pin>=0 || u<=lookup[Graph::code(q)])finish.push_back(u);
                }
            }
        }
        for(int v:finish)peak=std::max(peak,int(upper[v][255]));
    }
    template<class Callback>void adjacent(int u,bool fwd,Callback cb) const{
        const Row &p=perms[u];Row opts{};
        for(int i=0;i<8;++i)for(int j=0;j<8;++j)if(i!=j){
            int delta=(i^p[j])-(i^p[i]);
            if((freeMask&(1<<i)) || (fwd?delta>0:delta<0))opts[i]|=1<<j;
        }
        for(int root=0;root<7;++root){
            auto rec=[&](auto &&self,int last,int moved,int encoded)->void{
                if(opts[last]&(1<<root))cb(lookup[encoded^((p[last]^p[root])<<(3*last))],moved);
                int choices=opts[last]&~moved&~((2<<root)-1);
                while(choices){
                    int i=__builtin_ctz((unsigned)choices);choices&=choices-1;
                    self(self,i,moved|(1<<i),encoded^((p[last]^p[i])<<(3*last)));
                }
            };
            rec(rec,root,1<<root,code[u]);
        }
    }
    int wifeMask(int u)const{return (1<<perms[u][0])|(256<<perms[u][other]);}
    void push(int bound,int u,int mask,bool fixedNext,Weights weights,int parent){
        if(bound<=std::max(threshold,record))return;
        auto &masks=seen[u][{weights,fixedNext}];
        for(int a:masks)if(!(a&~mask))return;
        masks.erase(std::remove_if(masks.begin(),masks.end(),[&](int a){return !(mask&~a);}),masks.end());
        masks.push_back(mask);
        int handle=history.size();history.emplace_back(u,parent);
        heap.push({bound,u,mask,handle,fixedNext,std::move(weights)});
    }
    void search(){
        for(int u:finish)push(upper[u][255],u,wifeMask(u),false,{{255,1}},-1);
        while(!heap.empty() && expanded<cap && (long long)heap.size()<queueCap){
            auto n=heap.top();heap.pop();
            auto &masks=seen[n.id][{n.weights,n.fixedNext}];
            if(std::find(masks.begin(),masks.end(),n.mask)==masks.end())continue;
            ++expanded;
            int value=0;for(auto [s,w]:n.weights)value+=w;
            if(value>record){
                record=value;
                std::vector<int> path;
                for(int i=n.handle;i>=0;i=history[i].second)path.push_back(history[i].first);
                std::cout<<"record "<<record<<" reversed";
                for(auto it=path.rbegin();it!=path.rend();++it){std::cout<<" ";for(int w:perms[*it])std::cout<<w;}
                std::cout<<std::endl;
            }
            if(!built[n.id]){adjacent(n.id,false,[&](int u,int x){prev[n.id].push_back({u,x});});built[n.id]=true;}
            for(auto [u,x]:prev[n.id]){
                if(x==freeMask && n.fixedNext)continue;
                if((x&1) && (n.mask&(1<<perms[u][0])))continue;
                if((x&(1<<other)) && (n.mask&(256<<perms[u][other])))continue;
                ++tested;
                const bool needPlain=(x==freeMask || !(x&freeMask));
                const auto &env=needPlain?plain[u]:upper[u];
                int b=0;for(auto [s,w]:n.weights)b+=w*update(env,s,x);
                b=std::min(b,n.upper);
                if(b<=std::max(threshold,record))continue;
                std::array<int,256> coef{};
                for(auto [s,w]:n.weights){coef[s&~x]+=w;if((s&x)==x)coef[s]+=w;}
                Weights w;
                for(int s=0;s<256;++s)if(coef[s])w.emplace_back(s,coef[s]);
                push(b,u,n.mask|wifeMask(u),!(x&freeMask),std::move(w),n.handle);
            }
        }
        int hi=std::max(record,threshold);
        if(!heap.empty())hi=std::max(hi,heap.top().upper);
        std::cout<<"difference "<<other<<" positive_edges "<<edges<<" endpoint_orbits "<<finish.size()
                 <<" envelope "<<peak<<" threshold "<<threshold<<" expanded "<<expanded<<" checked "<<tested
                 <<" queue "<<heap.size()<<" lower "<<record<<" upper "<<hi<<std::endl;
    }
};
int main(int argc,char **argv){
    int pair=argc>1?std::atoi(argv[1]):1, threshold=argc>2?std::atoi(argv[2]):268;
    long long budget=argc>3?std::atoll(argv[3]):60000;
    Six s(pair,threshold,budget,300000);s.search();return 0;
}
