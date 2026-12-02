#define main sixEntry
#include "fixed-six.cpp"
#undef main
#include <functional>
struct Screen {
    Six &g;
    int limit,best=268,floor=0,done=0;
    long long nodes=0,checks=0;
    bool complete=true, verboseWitness=true;
    std::vector<int> path;
    std::function<int(int,int,int,const Weights &,int)> tighten;
    explicit Screen(Six &graph,int cap):g(graph),limit(cap){}
    void visit(int u,int visited,bool fixedNext,const Weights &weights) {
        auto &masks=g.seen[u][{weights,fixedNext}];
        for(int a:masks)if(!(a&~visited))return;
        masks.erase(std::remove_if(masks.begin(),masks.end(),[&](int a){return !(visited&~a);}),masks.end());
        masks.push_back(visited);
        if(++nodes>limit){complete=false;return;}
        int value=0;
        if(g.start<0 || g.start==u)for(auto [s,w]:weights)value+=w*g.initial[s];
        if(value>best) {
            best=value;if(verboseWitness){std::cout<<"record "<<best<<" reversed";
            for(int v:path){std::cout<<" ";for(int w:g.perms[v])std::cout<<w;}
            std::cout<<std::endl;}
        }
        if(u==g.start)return;
        if(!g.built[u]){g.adjacent(u,false,[&](int v,int x){g.prev[u].push_back({v,x});});g.built[u]=true;}
        for(auto [v,x]:g.prev[u]){
            if(!g.allowed[v] || (fixedNext && x==g.freeMask))continue;
            if((x&1) && (visited&(1<<g.perms[v][0])))continue;
            if((x&(1<<g.other)) && (visited&(256<<g.perms[v][g.other])))continue;
            ++checks;
            auto &env=(x==g.freeMask || !(x&g.freeMask))?g.plain[v]:g.upper[v];
            int bound=0;for(auto [s,w]:weights)bound+=w*update(env,s,x);
            if(bound<=std::max(floor,best))continue;
            if(tighten && tighten(v,x,visited,weights,std::max(floor,best))<=std::max(floor,best))continue;
            std::array<int,256> coef{};
            for(auto [s,w]:weights){coef[s&~x]+=w;if((s&x)==x)coef[s]+=w;}
            Weights child;for(int i=0;i<256;++i)if(coef[i])child.emplace_back(i,coef[i]);
            path.push_back(v);visit(v,visited|g.wifeMask(v),!(x&g.freeMask),child);path.pop_back();
            if(!complete)return;
        }
    }
    void test(int threshold){
        floor=threshold;complete=true;nodes=checks=done=0;g.seen.clear();g.seen.resize(g.perms.size());
        for(int u:g.finish) {
            if(g.upper[u][255]>std::max(floor,best)){path={u};visit(u,g.wifeMask(u),false,{{255,1}});}
            if(!complete)break;
            ++done;
        }
        std::cout<<"floor "<<floor<<" complete "<<complete<<" endpoints "<<done<<" nodes "<<nodes
                 <<" checks "<<checks<<" lower "<<best<<std::endl;
    }
};
#ifndef FIXED_SIX_BOUNDS_LIBRARY
int main(int argc,char **argv){
    int pair=argc>1?std::atoi(argv[1]):1,cap=argc>2?std::atoi(argv[2]):80000;
    int prefix=argc>3?std::atoi(argv[3]):-1;
    Six graph(pair,268,cap,0,prefix);
    std::cout<<"difference "<<pair<<" edges "<<graph.edges<<" endpoint_orbits "<<graph.finish.size()
             <<" envelope "<<graph.peak<<std::endl;
    Screen solver(graph,cap);
    if(prefix>=0){solver.test(268);return 0;}
    if(argc>4){for(int i=4;i<argc;++i){solver.test(std::atoi(argv[i]));if(!solver.complete)break;}return 0;}
    for(int t:{850,750,650,600,550,520,490,460,430,400,370,340,310,280,268}){
        solver.test(t);if(!solver.complete)break;
    }
}

#endif
