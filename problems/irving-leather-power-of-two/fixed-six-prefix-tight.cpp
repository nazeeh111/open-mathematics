#define FIXED_SIX_BOUNDS_LIBRARY
#include "fixed-six-bounds.cpp"

struct Refined {
    Six &g;
    std::array<std::vector<Bound>,8> first,full;
    std::vector<int> compact,translated;
    std::array<int,256> maskImage{};
    explicit Refined(Six &graph):g(graph),compact(g.perms.size(),-1),translated(g.perms.size(),-1) {
        assert(g.start>=0);
        int size=0;
        for(int u=0;u<(int)g.perms.size();++u) if(g.allowed[u])compact[u]=size++;
        for(int u=0;u<(int)g.perms.size();++u){
            Row q;for(int m=0;m<8;++m)q[m^g.other]=g.perms[u][m]^g.other;
            translated[u]=g.lookup[Graph::code(q)];
        }
        for(int s=0;s<256;++s)for(int m=0;m<8;++m)if(s&(1<<m))maskImage[s]|=1<<(m^g.other);
        std::vector<std::vector<Edge>> outgoing(g.perms.size());
        for(int u=0;u<(int)g.perms.size();++u)if(g.allowed[u] && g.upper[u][255]) {
            g.adjacent(u,true,[&](int v,int x){if(g.allowed[v] && x!=g.freeMask)outgoing[u].push_back({v,x});});
        }
        for(int f=0;f<8;++f){
            first[f].resize(size);full[f].resize(size);
            if(g.perms[g.start][0]==f)continue;
            first[f][compact[g.start]]=g.initial;
            for(const auto &layer:g.layers){
                for(int u:layer)if(g.allowed[u] && g.perms[u][0]!=f){
                    auto &b=full[f][compact[u]];auto &a=first[f][compact[u]];
                    int sw=g.swapFree[u];
                    if(compact[sw]<0 || g.perms[sw][0]==f)b=a;
                    else for(int s=0;s<256;++s)b[s]=std::max<unsigned>(a[s],update(first[f][compact[sw]],s,g.freeMask));
                }
                for(int u:layer)if(g.allowed[u] && g.perms[u][0]!=f && full[f][compact[u]][255]){
                    for(auto [v,x]:outgoing[u])if(g.perms[v][0]!=f){
                        auto &b=first[f][compact[v]];
                        const auto &a=(x&g.freeMask)?full[f][compact[u]]:first[f][compact[u]];
                        for(int s=0;s<256;++s)b[s]=std::max<unsigned>(b[s],update(a,s,x));
                    }
                }
            }
        }
    }
    int bound(int v,int x,int used,const Weights &weights,int cutoff) const{
        const auto &table=(x==g.freeMask || !(x&g.freeMask))?first:full;
        int answer=1000000000;
        for(int side=0;side<2;++side){
            int m=side?g.other:0,u=side?translated[v]:v;
            int blocked=((used>>(8*side))&255)&~(1<<g.perms[v][m]);
            while(blocked){
                int f=__builtin_ctz((unsigned)blocked);blocked&=blocked-1;
                const auto &a=table[side?(f^g.other):f][compact[u]];
                int value=0;
                for(auto [s,w]:weights)value+=w*update(a,side?maskImage[s]:s,side?maskImage[x]:x);
                answer=std::min(answer,value);if(answer<=cutoff)return answer;
            }
        }
        return answer;
    }
};
int main(int argc,char **argv){
    int d=argc>1?std::atoi(argv[1]):1,t=argc>2?std::atoi(argv[2]):1;
    Six g(d,268,0,0,t);Refined r(g);
    Screen s(g,argc>3?std::atoi(argv[3]):1000000);
    s.tighten=[&](int v,int x,int used,const Weights &w,int cutoff){return r.bound(v,x,used,w,cutoff);};
    if(argc>4) {size_t skip=std::atol(argv[4]);assert(skip<g.finish.size());g.finish.erase(g.finish.begin(),g.finish.begin()+skip);}
    s.test(268);
}
