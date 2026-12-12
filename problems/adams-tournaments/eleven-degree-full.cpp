// c++ -O3 -std=c++17 eleven-degree-full.cpp -o full && ./full 11
#include "extension-fragments.hpp"
#include <cstdlib>
#include <atomic>
#include <thread>
#include <iostream>
#include <optional>

bool cyclic(const Rows& h,unsigned subset) {
    for(unsigned a=subset;a;a&=a-1) {
        int i=__builtin_ctz(a);
        unsigned predecessors=subset&~(h[i]|(1u<<i));
        for(unsigned b=subset&h[i];b;b&=b-1)
            if(h[__builtin_ctz(b)]&predecessors) return true;
    }
    return false;
}

bool shortcutRequirements(const Rows& h,int n,unsigned& out,unsigned& in) {
    for(int u=0;u<n;++u) for(unsigned bits=h[u];bits;bits&=bits-1) {
        int v=__builtin_ctz(bits);
        if(!(h[u]&~h[v]&~(1u<<v)) && (h[v]&~h[u]&~(1u<<u))) {
            in|=1u<<u;
            out|=1u<<v;
        }
    }
    return !(out&in);
}

bool incidentDescent(const Paths& p,const std::array<int,11>& sums,int n,unsigned mask) {
    for(int i=0;i<n;++i) {
        int difference=sums[i];
        for(unsigned s=mask;s;s&=s-1) {
            int j=__builtin_ctz(s);
            difference-=p[i][j]+p[j][i];
        }
        if((mask>>i&1)?difference>0:difference<0) return true;
    }
    return false;
}

struct Census {
    unsigned long long middle=0,proto=0,checked=0,incident=0,other=0;
};

Census scan(const std::vector<Graph>& bases,int n,int stride,bool verify,bool central,
            std::atomic<unsigned>& cursor) {
    unsigned long long middle=0,proto=0,checked=0,incident=0,other=0;
    unsigned baseAll=(1u<<(n-2))-1, midAll=(1u<<(n-1))-1;
    for(;;) {
        unsigned index=cursor.fetch_add(stride);
        if(index>=bases.size()) break;
        if(stride==1 && index && index%16384==0) std::cerr<<"bases assigned "<<index<<std::endl;
        const auto& g=bases[index];
        std::optional<Fragments> fragments;
        for(unsigned y=0;y<=baseAll;++y) {
            int dy=pop(y);
            if(dy<(central?3:2) || dy>(n-2)/2) continue;
            Rows h{};
            h[n-2]=y;
            bool eligible=true;
            std::array<int,11> degrees{};
            for(int v=0;v<n-2;++v) {
                h[v]=g[v]|((y>>v&1)?0:1u<<(n-2));
                degrees[v]=pop(h[v]);
                if(degrees[v]<dy || degrees[v]>(central?6:n-4)) {eligible=false;break;}
            }
            if(!eligible) continue;
            degrees[n-2]=dy;
            ++middle;
            unsigned forcedOut=0,forcedIn=0;
            if(!shortcutRequirements(h,n-1,forcedOut,forcedIn)) continue;
            for(int v=0;v<n-1;++v) {
                if(!cyclic(h,h[v])) forcedIn|=1u<<v;
                if(!cyclic(h,midAll^(h[v]|(1u<<v)))) forcedOut|=1u<<v;
            }
            if(forcedIn&forcedOut) continue;
            ++proto;
            Paths p{}; std::array<int,11> sums{}; bool ready=false;
            for(int dx=central?4:3;dx<=std::min(central?4:(n-1)/2,dy+1);++dx) {
                unsigned out=forcedOut,in=forcedIn;
                for(int i=0;i<n-1;++i) {
                    if(degrees[i]==(central?6:n-4)) out|=1u<<i;
                    if(degrees[i]==dx-1) in|=1u<<i;
                }
                if(out&in || pop(out)>dx || n-1-pop(in)<dx) continue;
                unsigned free=midAll^(out|in);
                for(unsigned s=free;;s=(s-1)&free) {
                    unsigned x=s|out;
                    if(pop(x)==dx && cyclic(h,x) && cyclic(h,midAll^x)) {
                        ++checked;
                        if(!ready) {
                            if(!fragments) fragments.emplace(g,n-2);
                            p=fragments->add(y);
                            if(verify && p!=pathMatrix(h,n-1)) {
                                std::cerr<<"path matrix mismatch"<<std::endl; std::exit(1);
                            }
                            for(int i=0;i<n-1;++i) for(int j=0;j<n-1;++j) sums[i]+=p[i][j];
                            ready=true;
                        }
                        if(incidentDescent(p,sums,n-1,x)) ++incident;
                        else {
                            auto full=h; full[n-1]=x;
                            for(int i=0;i<n-1;++i) if(!(x>>i&1)) full[i]|=1u<<(n-1);
                            auto all=pathMatrix(full,n);
                            bool found=false;
                            for(int i=0;i<n;++i) for(unsigned b=full[i];b;b&=b-1) {
                                int j=__builtin_ctz(b);
                                if(all[i][j]-1<all[j][i]) found=true;
                            }
                            if(!found) {
                                std::cerr<<"candidate masks";
                                for(int i=0;i<n;++i) std::cerr<<' '<<full[i];
                                std::cerr<<std::endl; std::exit(1);
                            }
                            ++other;
                        }
                    }
                    if(!s) break;
                }
            }
        }
    }
    return {middle,proto,checked,incident,other};
}

int main(int argc,char** argv) {
    int n=argc>1?atoi(argv[1]):11;
    int workers=argc>2?atoi(argv[2]):1;
    int stride=argc>3?atoi(argv[3]):1;
    bool verify=argc>4 && atoi(argv[4]);
    if((n!=10 && n!=11) || stride<1 || workers<1 || workers>32) return 2;
    bool central=argc>5 && atoi(argv[5]);
    if(central && n!=11) return 2;
    auto bases=allBases(n-2,central);
    std::cout<<"order "<<n<<" base_types "<<bases.size()<<" stride "<<stride<<" central "<<central<<std::endl;
    std::vector<std::thread> pool;
    std::vector<Census> results(workers);
    std::atomic<unsigned> cursor{0};
    for(int w=0;w<workers;++w) pool.emplace_back([&,w]{
        results[w]=scan(bases,n,stride,verify,central,cursor);
    });
    for(auto& worker:pool) worker.join();
    Census total;
    for(auto part:results) {
        total.middle+=part.middle; total.proto+=part.proto; total.checked+=part.checked;
        total.incident+=part.incident; total.other+=part.other;
    }
    std::cout<<"minimum_middle_extensions "<<total.middle<<"\nconsistent_constraints "<<total.proto
             <<"\nlast_extensions_checked "<<total.checked<<"\napex_descent "<<total.incident
             <<"\nother_edge_descent "<<total.other<<'\n';
}
