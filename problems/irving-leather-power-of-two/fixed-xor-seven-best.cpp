#define main sevenEntry
#include "fixed-xor-seven.cpp"
#undef main
#include <queue>
struct Pending {
    int bound, v, visited, handle;
    Weights weights;
    bool operator<(const Pending &a) const {
        if (bound!=a.bound) return bound<a.bound;
        return handle>a.handle;
    }
};
int main(int argc,char **argv) {
    const long long cap=argc>1?std::atoll(argv[1]):250000;
    const bool refine=argc>2 && std::string(argv[2])=="refined";
    Seven s(cap,refine);
    std::priority_queue<Pending> pending;
    std::vector<std::pair<int,int>> history;
    auto add=[&](int bound,int v,int mask,Weights weights,int previous) {
        if (bound<=s.best) return;
        auto &masks=s.seen[v][weights];
        for (int m:masks) if ((m&~mask)==0)return;
        masks.erase(std::remove_if(masks.begin(),masks.end(),[&](int m){return (mask&~m)==0;}),masks.end());
        masks.push_back(mask);
        int id=history.size();history.emplace_back(v,previous);
        pending.push({bound,v,mask,id,std::move(weights)});
    };
    for (int v:s.ends) add(s.envelope[v][255],v,1<<s.matchings[v][0],{{255,1}},-1);
    long long expanded=0;
    while (!pending.empty() && expanded<cap) {
        Pending current=pending.top();pending.pop();
        if(current.bound<=s.best)break;
        auto &masks=s.seen[current.v][current.weights];
        if(std::find(masks.begin(),masks.end(),current.visited)==masks.end()) continue;
        ++expanded;
        int value=0;for(auto [a,w]:current.weights)value+=w;
        if(value>s.best) {
            s.best=value;
            std::vector<int> path;
            for(int id=current.handle;id>=0;id=history[id].second)path.push_back(history[id].first);
            std::cout<<"record "<<s.best<<" reversed";
            for(auto it=path.rbegin();it!=path.rend();++it){std::cout<<' ';for(int w:s.matchings[*it])std::cout<<w;}
            std::cout<<std::endl;
        }
        if(!s.built[current.v]) {
            s.neighbors(current.v,false,[&](int u,int x){s.prev[current.v].push_back({u,x});});s.built[current.v]=true;
        }
        for(auto [u,x]:s.prev[current.v]) {
            int wom=s.matchings[u][0];
            if((x&1) && (current.visited&(1<<wom))) continue;
            ++s.checked;
            int bound=0;
            for(auto [a,w]:current.weights)bound+=w*update(s.envelope[u],a,x);
            bound=std::min(bound,current.bound);
            if(refine && bound>s.best) {
                int forbidden=current.visited & ~(1<<wom);
                while(forbidden) {
                    int f=__builtin_ctz((unsigned)forbidden);forbidden&=forbidden-1;
                    int b=0;for(auto [a,w]:current.weights)b+=w*update(s.excluded[f][u],a,x);
                    bound=std::min(bound,b); if(bound<=s.best)break;
                }
            }
            if(bound<=s.best)continue;
            std::array<int,256> coef{};
            for(auto [a,w]:current.weights){coef[a&~x]+=w;if((a&x)==x)coef[a]+=w;}
            Weights child;
            for(int i=0;i<256;++i)if(coef[i])child.emplace_back(i,coef[i]);
            add(bound,u,current.visited|(1<<wom),std::move(child),current.handle);
        }
        if(expanded%50000==0)
            std::cout<<"expanded "<<expanded<<" upper "<<(pending.empty()?s.best:pending.top().bound)
                     <<" queue "<<pending.size()<<std::endl;
    }
    int upper=pending.empty()?s.best:std::max(s.best,pending.top().bound);
    std::cout<<"expanded "<<expanded<<" checked "<<s.checked<<" queue "<<pending.size()
             <<" lower "<<s.best<<" upper "<<upper<<std::endl;
}
