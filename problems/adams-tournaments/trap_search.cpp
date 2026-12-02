// c++ -std=c++17 -O3 trap_search.cpp -o trap-search.local
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using Graph = std::array<unsigned, 16>;
using Counts = std::array<std::array<int64_t,16>,16>;
using Edge = std::pair<int,int>;
unsigned bit(int i) {return 1u<<i;}
int first(unsigned s) {return __builtin_ctz(s);}

#include "trap_search_gradient.hpp"

void extend(const Graph& g, int u, unsigned free, std::array<int64_t,16>& counts) {
    for(unsigned opts=g[u]&free; opts; opts&=opts-1) {
        int v=first(opts);
        ++counts[v];
        extend(g,v,free^bit(v),counts);
    }
}

bool prime(const Graph& g,int n) {
    // Closure of a pair under vertices distinguishing two members.
    unsigned all=bit(n)-1;
    for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) {
        unsigned members=bit(a)|bit(b), newMembers=bit(b);
        while(newMembers && members!=all) {
            int v=first(newMembers);
            newMembers^=bit(v);
            unsigned additions=(g[a]^g[v])&all&~members;
            members |= additions;
            newMembers |= additions;
        }
        if(members!=all) return false;
    }
    return true;
}

struct Score {
    int64_t delta, mass;
    int a,b;
    int decreasing=0;
    double ratio() const {return static_cast<double>(delta)/mass;}
    bool operator<(Score q) const {
        return static_cast<__int128>(delta)*q.mass < static_cast<__int128>(q.delta)*mass;
    }
};
Score score(const Graph& g,int n) {
#ifdef CYCLE_GRADIENT
    Counts p=cycle_gradient(g,n);
#else
    Counts p{};
    for(int i=0;i<n;++i) extend(g,i,(bit(n)-1)^bit(i),p[i]);
    for(int v=0;v<n;++v) for(unsigned out=g[v];out;out&=out-1) --p[v][first(out)];
#endif
    Score worst{2,1,0,0};
    int decreases=0;
    for(int i=0;i<n;++i) for(unsigned opts=g[i];opts;opts&=opts-1) {
        int j=first(opts);
        #ifdef CYCLE_GRADIENT
        int64_t gain=p[j][i], lost=p[i][j];
#else
        int64_t gain=p[i][j], lost=p[j][i];
#endif
        Score s{gain-lost,std::max<int64_t>(1,gain+lost),i,j};
        decreases+=gain<lost;
        if(s<worst) worst=s;
    }
    worst.decreasing=decreases;
    return worst;
}

bool eligible(const Graph& g,int n,bool countMode) {
    if(countMode) {
        for(int i=0;i<n;++i) for(unsigned opts=g[i];opts;opts&=opts-1) {
            int j=first(opts);
            if(!(g[i]&~g[j]&~bit(j)) && (g[j]&~g[i]&~bit(i))) return false;
        }
    }
    return prime(g,n);
}

bool worse(Score a, Score b, bool countMode) {
    if(countMode && a.decreasing!=b.decreasing) return a.decreasing>b.decreasing;
    return a<b;
}

void flip(Graph& g,int i,int j) {g[i]^=bit(j); g[j]^=bit(i);}
Graph initial(int n,int restart,std::mt19937& rng) {
    Graph g{};
    // Vary between random orientations and circulants with one late vertex at even n.
    int q=n%2?n:n-1;
    std::vector<bool> step(q);
    for(int i=1;i<=q/2;++i) step[(rng()&1)?i:q-i]=true;
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
        bool forward=restart%2==0 && j<q ? step[j-i] : (rng()&1);
        if(forward) g[i]|=bit(j); else g[j]|=bit(i);
    }
    return g;
}

int main(int argc,char** argv) {
    if(argc!=4 && argc!=5) return 2;
    bool countMode=(argc==5);
    if(countMode && std::string(argv[4])!="count") return 2;
    int n=atoi(argv[1]), runs=atoi(argv[2]), steps=atoi(argv[3]);
    if(n<10 || n>16 || runs<1 || steps<2) return 2;
    std::mt19937 rng(12119+n);
    Score best{-2,1,0,0}, firstBest=best;
    best.decreasing=firstBest.decreasing=999;
    Graph bestGraph{};
    int tested=0;
    for(int r=0;r<runs;++r) {
        Graph g;
        do {g=initial(n,r,rng);} while(!eligible(g,n,countMode));
        Score current=score(g,n);
        if(worse(firstBest,current,countMode)) firstBest=current;
        if(worse(best,current,countMode)) {best=current;bestGraph=g;}
        for(int t=0;t<steps;++t) {
            Graph h=g;
            int i=rng()%n, j=rng()%n;
            if(i==j) j=(j+1)%n;
            // Triangle moves can jump between distinct balanced orientations.
            unsigned third=h[j]&~h[i]&~bit(i);
            if((h[i]&bit(j)) && third && (rng()&1)) {
                int skip=rng()%__builtin_popcount(third);
                while(skip--) third&=third-1;
                int k=first(third);
                flip(h,j,k);flip(h,k,i);
            }
            flip(h,i,j);
            if(!eligible(h,n,countMode)) continue;
            ++tested;
            Score next=score(h,n);
            if(worse(best,next,countMode)) {best=next;bestGraph=h;}
            double temperature=(countMode?0.8:0.035)*std::exp(-4.0*t/(steps-1));
            double u=(rng()+1.0)/4294967297.0;
            double change=next.ratio()-current.ratio();
            if(countMode) change=0.5*change+current.decreasing-next.decreasing;
            if(!worse(next,current,countMode) || std::log(u)*temperature < change) {
                g=h;current=next;
            }
        }
    }
    std::cout<<"order "<<n<<" restarts "<<runs<<" steps "<<steps<<" evaluated_proposals "<<tested
             <<" best_start "<<firstBest.delta<<'/'<<firstBest.mass
             <<" best_found "<<best.delta<<'/'<<best.mass<<" edge "<<best.a<<"->"<<best.b;
    if(countMode) std::cout<<" reducing_start "<<firstBest.decreasing<<" reducing_found "<<best.decreasing;
    std::cout<<" rows";
    for(int i=0;i<n;++i) std::cout<<' '<<bestGraph[i];
    std::cout<<'\n';
}
