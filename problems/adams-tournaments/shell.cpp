// Generate certificates for the degree-four second-neighborhood theorem.
// c++ -std=c++17 -O3 shell.cpp -o shell && ./shell > choices.out
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
using Mask = unsigned;
using Word = uint64_t;
using Row = array<int,64>;
int sizeOf(Mask m) { return __builtin_popcount(m); }
int first(Mask m) { assert(m); return __builtin_ctz(m); }
Mask bit(int i) { return 1u << i; }

struct Search {
    const int t, type, n;
    const Mask all;
    const array<Mask,4> inside;
    Mask g[11]{}, h[6]{};
    Word edge[11][11]{};
    unordered_map<Word,int> index;
    vector<Word> keys;
    vector<Row> coefficient;
    vector<int> order, residual;
    vector<vector<int>> divisors;
    int raw=0, degree=0, cases=0, maximizer=0, other=0;

    Search(int t, int type) : t(t), type(type), n(5+t), all(bit(n)-1),
        inside(type ? array<Mask,4>{10,12,9,0} : array<Mask,4>{2,4,9,3}) {
        assert(0<=t && t<=6);
        g[4]=15;
        int k=0;
        for(int i=5;i<n;i++) for(int j=5;j<n;j++) if(i!=j)
            edge[i][j]=Word(1)<<k++;
        id(0);
    }

    int id(Word key) {
        auto [it,added]=index.emplace(key,(int)keys.size());
        if(added) {
            keys.push_back(key);
            coefficient.push_back(Row{});
        }
        return it->second;
    }

    // All possible paths in the complete relaxation on B. A step to a
    // core vertex missing from an ordinary row forces its tail active.
    void visit(int v, int target, Mask free, Mask forced, Word term, int sign) {
        Mask next=(v<5 ? g[v] : all)&free;
        while(next) {
            int w=first(next);
            next-=bit(w);
            Mask need=forced;
            if(w<5 && !(g[v]&bit(w))) need|=bit(v);
            if(w!=target) {
                visit(w,target,free^bit(w),need,term|edge[v][w],sign);
                continue;
            }
            Mask used=(all^free)&~31u;
            assert(!(need&~used));
            auto& row=coefficient[id(term)];
            Mask optional=used^need;
            for(Mask s=optional;;s=(s-1)&optional) {
                row[(s|need)>>5]+=sign;
                if(!s) break;
            }
        }
    }

    // Only the map of exponent masks is reused between profiles.
    void prepare() {
        if(divisors.size()==keys.size()) return;
        for(size_t j=1;j<keys.size();j++) {
            Word m=keys[j];
            for(Word r=(m-1)&m;r;r=(r-1)&m) id(r);
        }
        order.clear();
        divisors.assign(keys.size(),{});
        residual.resize(keys.size());
        auto byDegree=[&](int u,int v) {
            int a=__builtin_popcountll(keys[u]), b=__builtin_popcountll(keys[v]);
            return a!=b ? a<b : keys[u]<keys[v];
        };
        for(size_t j=1;j<keys.size();j++) {
            order.push_back((int)j);
            Word m=keys[j];
            for(Word r=(m-1)&m;r;r=(r-1)&m) divisors[j].push_back(index.at(r));
            sort(divisors[j].rbegin(),divisors[j].rend(),byDegree);
        }
        sort(order.begin(),order.end(),byDegree);
    }

    // Retry from zero with an augmenting-path algorithm. Vertices 0..m-1
    // stand for monomials. Only negative ones can be adjacent to the sink.
    bool flow(Mask s) const {
        struct Arc { int to,reverse,capacity; };
        int source=(int)keys.size(), sink=source+1, demand=0;
        vector<vector<Arc>> gnet(sink+1);
        auto add=[&](int i,int j,int cap) {
            gnet[i].push_back({j,(int)gnet[j].size(),cap});
            gnet[j].push_back({i,(int)gnet[i].size()-1,0});
        };
        for(int j=0;j<source;j++) {
            int a=coefficient[j][s];
            if(a<0) add(j,sink,-a);
            if(a<=0) continue;
            demand+=a;
            add(source,j,a);
            if(coefficient[0][s]<0) add(j,0,a);
            for(int i:divisors[j]) if(coefficient[i][s]<0) add(j,i,a);
        }
        vector<int> distance(sink+1), pos(sink+1), queue(sink+1);
        auto push=[&](auto&& self,int i,int limit)->int {
            if(i==sink) return limit;
            while(pos[i]<(int)gnet[i].size()) {
                Arc& a=gnet[i][pos[i]];
                if(a.capacity && distance[a.to]==distance[i]+1) {
                    int d=self(self,a.to,min(limit,a.capacity));
                    if(d>0) {
                        a.capacity-=d;
                        gnet[a.to][a.reverse].capacity+=d;
                        return d;
                    }
                }
                ++pos[i];
            }
            return 0;
        };
        while(demand) {
            fill(distance.begin(),distance.end(),-1);
            distance[source]=0;
            queue[0]=source;
            int end=1;
            for(int k=0;k<end;k++) {
                int i=queue[k];
                for(auto a:gnet[i]) if(a.capacity && distance[a.to]<0) {
                    distance[a.to]=distance[i]+1;
                    queue[end++]=a.to;
                }
            }
            if(distance[sink]<0) return false;
            fill(pos.begin(),pos.end(),0);
            while(demand) {
                int d=push(push,source,demand);
                if(!d) break;
                demand-=d;
            }
        }
        return true;
    }

    bool check(Mask s) {
        int constant=coefficient[0][s];
        if(constant>0) return false;
        for(size_t j=1;j<keys.size();j++) residual[j]=coefficient[j][s];
        for(int j:order) if(residual[j]>0) {
            int a=residual[j];
            for(int i:divisors[j]) if(residual[i]<0) {
                int transfer=min(a,-residual[i]);
                residual[i]+=transfer;
                a-=transfer;
                if(!a) break;
            }
            constant+=a;
            if(constant>0) return flow(s);
        }
        return true;
    }

    bool certify(int y) {
        fill(coefficient.begin(),coefficient.end(),Row{});
        visit(4,y,all^bit(4),0,0,1);
        visit(y,4,all^bit(y),0,0,-1);
        prepare();
        for(Mask s=0;s<bit(t);s++) if(!check(s)) return false;
        return true;
    }

    void profile() {
        raw++;
        copy(inside.begin(),inside.end(),g);
        for(int b=0;b<t;b++) {
            g[5+b]=31^h[b];
            for(int i=0;i<4;i++) if(h[b]&bit(i)) g[i]|=bit(5+b);
        }
        for(int i=0;i<4;i++) if(sizeOf(g[i])<4) return;
        degree++;
        int best=0;
        for(int i=0;i<4;i++) {
            if(sizeOf(inside[i])>=2) best=max(best,sizeOf(g[i]));
            for(int j=0;j<4;j++) if(inside[i]&bit(j)) {
                if(!(g[i]&~(g[j]|bit(j))) && (g[j]&~g[i])) return;
            }
        }
        cases++;
        Mask chosen=0;
        for(int rank=3;rank>=0 && !chosen;rank--) for(int i=3;i>=0;i--) {
            int r=2*(sizeOf(inside[i])>=2)+(sizeOf(g[i])==best);
            if(rank==r && certify(i)) {
                chosen=bit(i);
                if(rank==3) maximizer++; else other++;
                break;
            }
        }
        if(!chosen || ((t<=5 || type==1) && maximizer!=cases)) {
            cerr<<"Uncertified profile "<<t<<" "<<type;
            for(int b=0;b<t;b++) cerr<<" "<<h[b];
            cerr<<"\n";
            exit(1);
        }
        cout<<t<<" "<<type;
        for(int b=0;b<t;b++) cout<<" "<<h[b];
        cout<<" "<<chosen<<"\n";
    }

    void enumerate(int b=0,Mask start=1) {
        if(b==t) { profile(); return; }
        for(Mask col=start;col<=15;col++) {
            h[b]=col;
            enumerate(b+1,col);
        }
    }

    void run() {
        enumerate();
        assert(maximizer+other==cases);
        cerr<<t<<" "<<type<<" "<<raw<<" "<<degree<<" "<<cases<<" "
            <<maximizer<<" "<<other<<" "<<cases*bit(t)<<"\n";
    }
};
}

int main() {
    cerr<<"t type raw degree retained best other supports\n";
    for(int t=0;t<=6;t++) for(int type=0;type<2;type++) Search(t,type).run();
    return cout.flush().good()?0:1;
}
