// c++ -std=c++17 -O3 score-basin.cpp -o score-basin.local
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Graph=array<unsigned,16>;
using Counts=array<array<int64_t,16>,16>;
unsigned bit(int i){return 1u<<i;}
int first(unsigned s){return __builtin_ctz(s);}
#include "trap_search_gradient.hpp"

bool eligible(const Graph& g,int n){
    unsigned all=bit(n)-1;
    for(int i=0;i<n;++i)for(unsigned opts=g[i];opts;opts&=opts-1){
        int j=first(opts);
        if(!(g[i]&~g[j]&~bit(j)) && (g[j]&~g[i]&~bit(i)))return false;
    }
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
        unsigned members=bit(i)|bit(j),front=bit(j);
        while(front && members!=all){
            int k=first(front);front^=bit(k);
            unsigned added=(g[i]^g[k])&all&~members;
            members|=added;front|=added;
        }
        if(members!=all)return false;
    }
    return true;
}

struct Edges{int negative=0;int64_t least=INT64_MAX;bool directed=false;};
Edges inspect(const Graph& g,int n,const Counts& d){
    Edges e;Graph w{};
    for(int i=0;i<n;++i)for(unsigned opts=g[i];opts;opts&=opts-1){
        int j=first(opts);int64_t delta=d[j][i]-d[i][j];
        if(delta>=0) w[i]|=bit(j); else ++e.negative;
        e.least=min(e.least,delta);
    }
    // W has a directed cycle iff repeated source deletions get stuck.
    unsigned alive=bit(n)-1;
    while(alive){
        unsigned incoming=0;
        for(unsigned opts=alive;opts;opts&=opts-1)incoming|=w[first(opts)];
        unsigned sources=alive&~incoming;
        if(!sources){e.directed=true;break;}
        alive^=sources;
    }
    return e;
}

struct Move{int a,b,c;int64_t delta;};
Graph switched(Graph g,const Move& k) {
    g[k.a]^=bit(k.b)|bit(k.c);g[k.b]^=bit(k.a)|bit(k.c);g[k.c]^=bit(k.a)|bit(k.b);
    return g;
}

vector<Move> moves(const Graph& g,int n,const Counts& d){
    array<Counts,16> omit{};
    for(int i=0;i<n;++i){
        Graph h{};
        for(int j=0;j<n;++j)if(j!=i)
            h[j-(j>i)]=(g[j]&(bit(i)-1))|((g[j]>>(i+1))<<i);
        omit[i]=cycle_gradient(h,n-1);
    }
    auto pairs=[&](int i,int j,int k){
        int a=j-(j>i),b=k-(k>i);
        return omit[i][a][b]+omit[i][b][a];
    };
    vector<Move> all;
    for(int i=0;i<n;++i)for(unsigned opts=g[i];opts;opts&=opts-1){
        int j=first(opts);if(j<i)continue;
        for(unsigned cs=g[j]&~g[i]&~((2u<<i)-1);cs;cs&=cs-1){
            int k=first(cs);
            int64_t single=d[j][i]-d[i][j]+d[k][j]-d[j][k]+d[i][k]-d[k][i];
            all.push_back({i,j,k,single+pairs(i,j,k)+pairs(j,i,k)+pairs(k,i,j)+3});
        }
    }
    return all;
}

void dump(const char* label,const Graph& g,int n,int deg,int64_t least,int64_t switchMin) {
    cout<<label<<" order "<<n<<" decreasing "<<deg<<" worst "<<least<<" min_switch "<<switchMin<<" rows";
    for(int i=0;i<n;++i)cout<<" "<<g[i];
    cout<<endl;
}

Graph seed(int n,int mode,mt19937& rng){
    Graph g{};
    do{
        g={};int q=n%2?n:n-1;
        unsigned steps=0;
        for(int k=1;k<=q/2;++k)steps|=bit(rng()&1?k:q-k);
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
            bool forward=mode && j<q ? (steps&bit(j-i))!=0 : (rng()&1)!=0;
            if(forward)g[i]|=bit(j);else g[j]|=bit(i);
        }
    }while(!eligible(g,n));
    return g;
}

int descent(int argc,char** argv){
    if(argc!=3)return 1;
    int n=atoi(argv[1]), runs=atoi(argv[2]);
    if(n<10 || n>16 || runs<1)return 1;
    mt19937 rng(882740+n);
    int visited=0, strict=0, strictHard=0, good=0, endpoints=0, plateaus=0, downhill=0;
    int best=999;bool cycleReported=false;
    for(int r=0;r<runs;++r){
        auto g=seed(n,r%2,rng);
        set<Graph> seen;
        int flats=0;
        for(int round=0;;++round){
            seen.insert(g);
            auto d=cycle_gradient(g,n);auto e=inspect(g,n,d);++visited;
            auto choices=moves(g,n,d);
            shuffle(choices.begin(),choices.end(),rng);
            stable_sort(choices.begin(),choices.end(),[](Move a,Move b){return a.delta<b.delta;});
            if(choices.empty())abort();
            auto m=choices.front().delta;
            if(!e.negative || (e.directed && !cycleReported)) {
                dump(!e.negative?"counterexample":"W-cycle",g,n,e.negative,e.least,m);
                cycleReported|=e.directed;
                if(!e.negative)return 0;
            }
            if(m>=0){
                if(m==0 && flats<6){
                    auto next=find_if(choices.begin(),choices.end(),[&](Move k){
                        return !k.delta && !seen.count(switched(g,k));
                    });
                    if(next!=choices.end()){++flats;g=switched(g,*next);continue;}
                }
                strict+=m>0; plateaus+=m==0;
                bool hard=eligible(g,n);
                strictHard+=(m>0 && hard);
                good+=(m>=3 && hard);
                if(m>0 && hard){
                    if(e.negative<best){best=e.negative;dump("strict-hard",g,n,e.negative,e.least,m);}
                }
                for(auto k:choices){
                        auto v=switched(g,k);auto f=inspect(v,n,cycle_gradient(v,n));++endpoints;
                        if(!f.negative || (f.directed && !cycleReported)){
                            dump(!f.negative?"counterexample-neighbor":"W-cycle-neighbor",v,n,f.negative,f.least,-k.delta);
                            cycleReported|=f.directed;
                            if(!f.negative)return 0;
                        }
                }
                break;
            }
            // Prefer a downhill switch preserving the necessary structural conditions.
            // Alternating runs take unrestricted steepest descent instead.
            auto next=choices.begin();
            if(r%3) {
                auto hard=find_if(choices.begin(),choices.end(),[&](Move k){
                    return k.delta<0 && eligible(switched(g,k),n);
                });
                if(hard!=choices.end())next=hard;
            }
            g=switched(g,*next);++downhill;flats=0;
        }
    }
    cout<<"summary "<<n<<" runs "<<runs<<" states "<<visited<<" downhill "<<downhill
        <<" strict "<<strict<<" plateau "<<plateaus<<" strict_hard "<<strictHard
        <<" hard_margin_at_least_three "<<good<<" adjacent_states_checked "<<endpoints<<endl;
    return 0;
}

int nearby(int radius) {
    const int n=13;
    Graph seedGraph{};
    unsigned row=2458, all=bit(n)-1;
    for(int i=0;i<n;++i){
        seedGraph[i]=row;
        row=((row<<1)&all)|(row>>(n-1));
    }
    vector<pair<int,int>> pairs;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)pairs.emplace_back(i,j);
    vector<int> chosen;
    int tested=0,hard=0,strict=0,strong=0,best=999,adjacent=0;
    bool reported=false;
    auto visit=[&](auto&& self,int low,int left)->void{
        if(left){
            for(int j=low;j<=(int)pairs.size()-left;++j){
                chosen.push_back(j);self(self,j+1,left-1);chosen.pop_back();
            }
            return;
        }
        // Check only the least list of changed pair indices in each rotation orbit.
        for(int shift=1;shift<n;++shift){
            vector<int> rotated;
            for(int e:chosen) {
                auto [i,j]=pairs[e];
                i=(i+shift)%n;j=(j+shift)%n;
                if(i>j)swap(i,j);
                rotated.push_back(lower_bound(pairs.begin(),pairs.end(),make_pair(i,j))-pairs.begin());
            }
            sort(rotated.begin(),rotated.end());if(rotated<chosen)return;
        }
        ++tested;
        auto g=seedGraph;
        for(int e:chosen){
            auto [i,j]=pairs[e];g[i]^=bit(j);g[j]^=bit(i);
        }
        if(!eligible(g,n))return;
        ++hard;auto d=cycle_gradient(g,n);auto e=inspect(g,n,d);
        if(!e.negative || (!reported && e.directed)){
            dump(e.negative?"W-cycle":"counterexample",g,n,e.negative,e.least,0);
            reported|=e.directed;
        }
        auto opts=moves(g,n,d);
        int64_t least=INT64_MAX;for(auto k:opts)least=min(least,k.delta);
        if(least<=0)return;
        ++strict;strong+=least>=3;
        if(e.negative<best){best=e.negative;dump("nearby-strict",g,n,best,e.least,least);}
        for(auto k:opts){
            auto v=switched(g,k);auto f=inspect(v,n,cycle_gradient(v,n));++adjacent;
            if(!f.negative || (!reported && f.directed)){
                dump(f.negative?"W-cycle-neighbor":"counterexample-neighbor",v,n,f.negative,f.least,-k.delta);
                reported|=f.directed;
            }
        }
    };
    visit(visit,0,radius);
    cout<<"radius "<<radius<<" rotated_representatives "<<tested<<" hard "<<hard
        <<" strict "<<strict<<" hard_margin_at_least_three "<<strong<<" adjacent_states_checked "<<adjacent<<endl;
    return 0;
}

int main(int argc,char** argv){
    if(argc==3 && string(argv[1])=="nearby"){
        int radius=atoi(argv[2]);
        if(radius<0 || radius>3)return 2;
        return nearby(radius);
    }
    return descent(argc,argv);
}
