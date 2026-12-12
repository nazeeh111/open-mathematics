// Verify a graph6 catalogue by the labelled mass formula. No nauty dependency.
// The optional third argument writes the records that pass the cut test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Mass = unsigned __int128;
using Set = uint32_t;
constexpr int limit = 15;
using Histogram = array<int,5>;
map<Histogram,Mass> memo;

void require(bool valid, const string& why) {
    if (!valid) throw runtime_error(why);
}
string decimal(Mass n) {
    if (n < 10) return string(1, char('0' + int(n)));
    return decimal(n/10) + char('0'+int(n%10));
}
Mass factorial(int n) {
    Mass r = 1;
    for (int i=2; i<=n; ++i) r *= i;
    return r;
}
Mass choose(int n, int k) {
    return factorial(n) / (factorial(k)*factorial(n-k));
}

Mass labelled(Histogram h);
Mass neighbours(const Histogram& left, Histogram next, int need, int d) {
    if (need==0) return labelled(next);
    if (!d) return 0;
    Mass count = 0;
    for (int i=0; i<=min(left[d],need); ++i) {
        Histogram b = next;
        b[d] -= i;
        if (d>1) b[d-1] += i;
        count += choose(left[d],i)*neighbours(left,b,need-i,d-1);
    }
    return count;
}
Mass labelled(Histogram h) {
    int d = 4;
    while (d && !h[d]) --d;
    if (!d) return 1;
    if (memo.count(h)) return memo.at(h);
    auto left = h;
    --left[d]; // Expose the neighbourhood of one fixed label of maximum degree.
    return memo[h] = neighbours(left,left,d,d);
}

int first(Set s) { return __builtin_ctz(s); }
int weight(Set s) { return __builtin_popcount(s); }
Set point(int i) { return Set(1)<<i; }

struct Graph {
    int n = 0;
    Set adj[limit]{};
    explicit Graph(const string& word, bool sixPorts=false) {
        require(!word.empty(),"empty graph record");
        for (unsigned char c: word) require(c>=63 && c<=126,"graph6 byte");
        n = word[0]-63;
        require(5<=n && n<=limit,"order outside catalogue");
        int bits = n*(n-1)/2;
        require(int(word.size())==1+(bits+5)/6,"graph6 length");
        auto get = [&](int i) { return (word[1+i/6]-63) & (32>>(i%6)); };
        int pos=0;
        for (int j=1;j<n;++j) for (int i=0;i<j;++i) if(get(pos++)) {
            adj[i] |= point(j);
            adj[j] |= point(i);
        }
        while (pos%6) require(!get(pos++),"nonzero graph6 padding");
        int ports=0;
        for (int i=0;i<n;++i) {
            int d=weight(adj[i]);
            require(d==4 || (sixPorts && d==3),"degree");
            ports+=4-d;
        }
        require(ports==(sixPorts?6:0),"port count");
    }

    // Assign an isomorphism-invariant initial colour using closed walk counts.
    // Correctness needs only invariance. Ties are resolved by a complete search.
    using Cells = vector<Set>;
    Cells colours() const {
        map<array<int,7>,Set> groups;
        for (int v=0;v<n;++v) {
            array<int,limit> a{}; a[v]=1;
            array<int,7> key{};
            for (int k=1;k<=9;++k) {
                array<int,limit> b{};
                for (int w=0;w<n;++w)
                    for (Set s=adj[w];s;s&=s-1) b[w]+=a[first(s)];
                a=b;
                if(k>=3) key[k-3]=a[v];
            }
            groups[key] |= point(v);
        }
        Cells result;
        for (auto& a:groups) result.push_back(a.second);
        return result;
    }

    // The code is the minimum upper triangle at the leaves. Every leaf
    // attaining the same code is reached by exactly one automorphism.
    Mass automorphisms=0;
    string best;
    void search(Cells cells) {
        while (int(cells.size())<n) {
            Cells finer;
            for (Set cell: cells) {
                bool split=false;
                if (cell&(cell-1)) {
                    for (Set other: cells) {
                        Set buckets[5]{};
                        for (Set a=cell;a;a&=a-1)
                            buckets[weight(adj[first(a)]&other)] |= a&-a;
                        if (buckets[weight(adj[first(cell)]&other)]==cell) continue;
                        for (Set b:buckets) if(b) finer.push_back(b);
                        split=true;
                        break;
                    }
                }
                if (!split) finer.push_back(cell);
            }
            if (cells.size()==finer.size()) break;
            cells.swap(finer);
        }
        if (int(cells.size())==n) {
            string code(n*2,0);
            for (int i=0;i<n;++i) {
                Set mask = 0;
                for (int j=0;j<i;++j)
                    if (adj[first(cells[i])]&cells[j]) mask |= point(j);
                code[2*i]=char(mask>>8); code[2*i+1]=char(mask&255);
            }
            if (best.empty() || code<best) { best=code; automorphisms=1; }
            else if (code==best) ++automorphisms;
            return;
        }
        int pick=-1;
        for (int i=0;i<int(cells.size());++i)
            if (weight(cells[i])>1 && (pick<0 || weight(cells[i])<weight(cells[pick]))) pick=i;
        for (Set s=cells[pick];s;s&=s-1) {
            Cells child=cells;
            Set v=s&-s;
            child[pick]^=v;
            child.insert(child.begin()+pick,v);
            search(child);
        }
    }

    // Only the shore avoiding vertex n-1 is scanned. The other shore
    // induces the same cut. The recurrence adds one vertex at a time.
    bool atom() const {
        int boundary[1<<(limit-1)];
        boundary[0]=0;
        for (Set s=1;s<point(n-1);++s) {
            Set t=s&(s-1);
            boundary[s]=boundary[t]+4-2*weight(adj[first(s)]&t);
            if (t && weight(s)<=n-2 && boundary[s]<=4) return false;
        }
        return true;
    }
};

#ifndef CATALOGUE_LIBRARY
int main(int argc,char**argv) try {
    require(3<=argc && argc<=5,"usage: catalogue first-order last-order [atom-output [orbit-output]] < catalogue.g6");
    int start=stoi(argv[1]),end=stoi(argv[2]);
    require(start>=5 && start<=end && end<=limit,"invalid range");
    ofstream out,orbits;
    if (argc>=4) { out.open(argv[3]); require(bool(out),"cannot write atom list"); }
    if (argc==5) { orbits.open(argv[4]); require(bool(orbits),"cannot write orbit list"); }
    map<int,set<string>> seen;
    map<int,Mass> mass;
    map<int,int> count;
    string line;
    while (getline(cin,line)) {
        Graph g(line);
        require(start<=g.n && g.n<=end,"extra order");
        g.search(g.colours());
        require(seen[g.n].insert(g.best).second,"isomorphic duplicate");
        Mass fact=factorial(g.n);
        require(g.automorphisms>0 && fact%g.automorphisms==0,"orbit size");
        mass[g.n]+=fact/g.automorphisms;
        bool selected=g.atom();
        if(argc==5) orbits<<line<<' '<<decimal(fact/g.automorphisms)<<' '<<selected<<'\n';
        if(selected) {
            ++count[g.n];
            if (argc>=4) out<<line<<'\n';
        }
    }
    require(cin.eof(),"input failure");
    if (argc>=4) { out.close(); require(bool(out),"output failure"); }
    if (argc==5) { orbits.close(); require(bool(orbits),"orbit output failure"); }
    cout<<"order graphs labelled atoms\n";
    for (int n=start;n<=end;++n) {
        Mass total=labelled({0,0,0,0,n});
        cout<<n<<' '<<seen[n].size()<<' '<<decimal(mass[n])<<' '<<count[n]<<endl;
        require(total==mass[n],"labelled count mismatch at order "+to_string(n));
    }
    return 0;
} catch (const exception& ex) {
    cerr<<"catalogue: "<<ex.what()<<'\n';
    return 1;
}
#endif
