// A pool of binary colorings for the tests in ladder-passages.tex.
// The separate verifier reconstructs every needed cover from the colorings.
// Input rows: local record number, dual order, then cubic rotations.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Enable assertions"
#endif
using namespace std;
using Bits = uint64_t;
int size_of(Bits x) { return __builtin_popcountll(x); }
int first(Bits x) { assert(x); return __builtin_ctzll(x); }
Bits bit(int i) { return Bits(1) << i; }
#define EACH(i,z) for (Bits work_##i=(z), i=0; work_##i && (i=first(work_##i),true); work_##i&=work_##i-1)

struct Search {
    int n, nf;
    array<int,3> adj[64];
    Bits neighbors[64], star[40], all;
    int side[64][64];
    vector<array<int,4>> tree;
    set<Bits> answers;

    void read() {
        cin >> n;
        assert(6 <= n && n <= 60 && n%2==0);
        all=bit(n)-1;
        for (int i=0; i<n; ++i) {
            neighbors[i]=0;
            for (int& j : adj[i]) {
                cin >> j;
                assert(cin && 0<=j && j<n);
                neighbors[i] |= bit(j);
            }
            assert(size_of(neighbors[i])==3);
        }
        memset(side,-1,sizeof side);
        nf=0;
        for (int i=0; i<n; ++i) for (int j : adj[i]) {
            if (side[i][j]>=0) continue;
            assert(nf<40);
            star[nf]=0;
            int u=i, v=j;
            do {
                assert(side[u][v]<0);
                side[u][v]=nf;
                star[nf] |= bit(u);
                int k=int(find(adj[v].begin(),adj[v].end(),u)-adj[v].begin());
                assert(k<3);
                u=v;
                v=adj[u][(k+1)%3];
            } while (u!=i || v!=j);
            ++nf;
        }
        assert(nf==2+n/2);
        // Record a primal spanning tree to integrate each even edge set.
        tree.clear();
        Bits seen=1;
        while (size_of(seen)<nf) {
            Bits before=seen;
            for (int i=0; i<n; ++i) for (int j : adj[i]) {
                int a=side[i][j], b=side[j][i];
                if ((seen&bit(a)) && !(seen&bit(b))) {
                    seen |= bit(b);
                    tree.push_back({a,b,i,j});
                }
            }
            assert(before!=seen);
        }
    }

    void save(const Bits edges[]) {
        Bits color=0;
        for (auto [a,b,i,j] : tree) {
            if (bool(color&bit(a)) != bool(edges[i]&bit(j))) color |= bit(b);
        }
        answers.insert(color);
    }

    int along(int i, int j, int site) {
        for (int u : adj[i]) if (u!=j && (star[site]&bit(u))) return u;
        assert(false);
        return -1;
    }

    // If a vertex has residual degree three, omit one edge at it.
    // All other retained vertices have a forced degree.  The same
    // recursion serves spanning cycles and prescribed open paths.
    Bits left, avail[64], off[64], links[64];
    template<class Visit> bool matching(Bits free, Visit& visit) {
        if (!free) {
            for (int i=0; i<n; ++i)
                links[i]=(left&bit(i)) ? avail[i]&~off[i] : 0;
            return visit();
        }
        int pivot=-1, best=4;
        EACH(i,free) {
            int c=size_of(neighbors[i]&free);
            if (!c) return false;
            if (c<best) { best=c; pivot=int(i); if (best==1) break; }
        }
        EACH(i,neighbors[pivot]&free) {
            off[pivot]=bit(i);
            off[i]=bit(pivot);
            if (matching(free^bit(pivot)^bit(i),visit)) return true;
        }
        return false;
    }

    template<class Visit> void cover(Bits remove, Bits ends, Visit visit) {
        assert(!(ends&remove));
        left=all^remove;
        Bits free=0;
        EACH(i,left) {
            avail[i]=neighbors[i]&left;
            int gap=size_of(avail[i])-2+int((ends>>i)&1);
            if (gap<0 || gap>1) return;
            if (gap) free|=bit(i);
            off[i]=0;
        }
        matching(free,visit);
    }

    int groups(Bits& initial) {
        Bits remaining=left;
        int k=0;
        while (remaining) {
            if (++k>2) return k;
            Bits part=0;
            int i=first(remaining), prev=-1;
            while (!(part&bit(i))) {
                part|=bit(i);
                int j=first(links[i] & ~(prev<0 ? 0 : bit(prev)));
                prev=i;
                i=j;
            }
            if (k==1) initial=part;
            remaining^=part;
        }
        return k;
    }

    // Each entry is a bit set of possible missing vertices.  The
    // all-ones mask on n vertices denotes a solution with none missing.
    // At the two ends of ij, number the outside ports 0,1 and 2,3.
    // Ports 0 and 2 lie along the same face. Slots in this table are
    // V, 02, 12, 03, 13, H. Row pairs 01,23 are recorded by "without".
    Bits slot[64][64][6], without[64];
    void discover() {
        memset(slot,0,sizeof slot);
        memset(without,0,sizeof without);
        answers.clear();
        for (int hole=-1; hole<n; ++hole) {
            Bits gap=hole<0 ? 0 : bit(hole);
            Bits word=gap ? gap : all;
            cover(gap,0,[&]() {
                Bits one=0;
                int k=groups(one);
                if (k>2) return false;
                assert(hole>=0 || k!=1); // the data are non-Hamiltonian
                bool keep=false;
                if (k==1 && without[hole]!=all) {
                    without[hole]=all;
                    keep=true;
                }
                EACH(i,left) for (int j : adj[i]) if (left&bit(j)) {
                    int s;
                    if (!(links[i]&bit(j))) {
                        if (k==2 && bool(one&bit(i))==bool(one&bit(j))) continue;
                        s=(k==1 ? 0 : 5);
                    } else {
                        if (k!=1) continue;
                        int f=side[i][j];
                        int a=along(i,j,f), b=along(j,i,f);
                        s=1+(!(links[i]&bit(a)))+2*(!(links[j]&bit(b)));
                    }
                    auto& z=slot[i][j][s];
                    if (!(z&word)) { z|=word; keep=true; }
                }
                if (keep) save(links);
                return false;
            });
        }
        // One spanning cycle avoiding faces i,j supplies a row
        // contact in every applicable test at i or j.
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) {
            if (without[i]==all && without[j]==all) continue;
            cover(bit(i)|bit(j),0,[&]() {
                Bits one=0;
                if (groups(one)!=1) return false;
                without[i]|=bit(j);
                without[j]|=bit(i);
                save(links);
                return true;
            });
        }
    }
    // Can a matching of occupied two-triangle regions miss the
    // candidates AND touch every currently useful site?
    Bits touch[64][64];
    bool block(Bits pending, Bits free) {
        if (!pending) return true;
        Bits options=0;
        int best=10000;
        EACH(f,pending) {
            Bits s=star[f]&free;
            int ways=0;
            EACH(i,s) ways+=size_of(neighbors[i]&free);
            if (!ways) return false;
            if (ways<best) { best=ways; options=s; }
        }
        EACH(i,options) EACH(j,neighbors[i]&free) {
            if (block(pending&~touch[i][j],free^bit(i)^bit(j))) return true;
        }
        return false;
    }

    bool supplement_needed(Bits root, Bits omit) {
        if (omit==all) return false;
        Bits sites=0;
        for (int f=0; f<nf; ++f) if (!(star[f]&root) && (star[f]&omit)) {
            bool good=true;
            if (size_of(star[f])!=4) {
                Bits rest=star[f]&~omit;
                EACH(i,rest) if (neighbors[i]&rest) { good=false; break; }
            }
            if (good) sites|=bit(f);
        }
        return block(sites,all&~(root|omit));
    }

    // Search the exterior directly for up to two additional missing
    // triangles.  Close the prescribed strands through the old root
    // or old pair to store the result as a cut, regardless of the
    // pairing that the expanded region will ultimately supply.
    int enlarged;
    void improve(int i,int j,const vector<string>& alternatives) {
        ++enlarged;
        bool single=alternatives.size()==1;
        Bits region=bit(i)|(single ? 0 : bit(j));
        int u=side[i][j],v=side[j][i];
        int p[]={along(i,j,u),along(i,j,v),along(j,i,u),along(j,i,v)};
        EACH(a,all^region) EACH(b,all^region) if (a<b) {
            Bits gone=region|bit(a)|bit(b);
            bool found=false;
            for (const auto& q : alternatives) {
                Bits ends=0;
                for (char x : q) ends|=bit(p[x-'0']);
                if ((ends&gone) || size_of(ends)!=int(q.size())) continue;
                cover(gone,ends,[&]() {
                    Bits seen=0;
                    for (int r=0; r<int(q.size()); r+=2) {
                        int s=p[q[r]-'0'],t=p[q[r+1]-'0'],prev=-1;
                        while (s!=t) {
                            if (seen&bit(s)) return false;
                            seen|=bit(s);
                            Bits ways=links[s] & ~(prev<0 ? 0 : bit(prev));
                            if (!ways) return false;
                            prev=s;
                            s=first(ways);
                        }
                        if (seen&bit(t)) return false;
                        seen|=bit(t);
                    }
                    if (seen!=left) return false;
                    auto add=[&](int x,int y) {
                        links[x]|=bit(y); links[y]|=bit(x);
                    };
                    for (char c : q) add(c<'2' ? i : j,p[c-'0']);
                    if (!single && size_of(links[i])==1) add(i,j);
                    save(links);
                    found=true;
                    return true;
                });
                if (found) break;
            }
        }
    }

    void run(int label) {
        discover();
        enlarged=0;
        for (int i=0; i<n; ++i) for (int j : adj[i]) {
            touch[i][j]=0;
            for (int f=0; f<nf; ++f)
                if (star[f]&(bit(i)|bit(j))) touch[i][j]|=bit(f);
        }
        const vector<vector<string>> patterns={
            {"01","02"},{"01","13"},{"23","02"},{"23","13"},
            {"01","0123"},{"23","0123"},{"02","0213"},{"13","0213"},
            {"12","0123"},{"03","0123"}};
        for (int i=0; i<n; ++i) for (int j : adj[i]) {
            auto q=slot[i][j];
            if (supplement_needed(bit(i),q[0]|(without[j]==all ? bit(j) : 0)))
                improve(i,j,{"01"});
            if (i>j) continue;
            Bits h=q[5],v=q[0];
            Bits a=without[j]==all ? all : without[j]&~bit(i);
            Bits c=without[i]==all ? all : without[i]&~bit(j);
            int k=0;
            for (Bits omit : {a|q[1],a|q[4],c|q[1],c|q[4],a|h,c|h,
                              v|q[1],v|q[4],q[2]|h,q[3]|h}) {
                if (supplement_needed(bit(i)|bit(j),omit))
                    improve(i,j,patterns[k]);
                ++k;
            }
        }
        cout<<n<<' '<<label;
        for (Bits c : answers) cout<<' '<<c;
        cout<<'\n';
        cerr<<n<<' '<<label<<" supplements "<<enlarged<<" masks "<<answers.size()<<'\n';
    }
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Search s;
    int label;
    while (cin>>label) {
        s.read();
        s.run(label);
    }
    return cin.eof() ? 0 : 1;
}
