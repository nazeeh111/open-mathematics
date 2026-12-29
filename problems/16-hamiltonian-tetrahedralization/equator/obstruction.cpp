// Finite obstruction for a single copy, allowing outside changes.
// Build in C++17, with assertions enabled. Input is block.txt.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;

using Point = array<long long, 3>;
using State = vector<int>;
constexpr int n = 14, lim = 1 << n;
constexpr size_t nc = 1060;
using Orders = bitset<nc>;

array<Point,n> P;
array<int,lim> sig{}, odd{};
array<Orders,lim> cyclic;
vector<vector<int>> orders;
set<int> protected_faces;
array<vector<int>,lim> parts;

int lower(int a) { return a & -a; }
int id(int a) { assert(a && lower(a)==a); return __builtin_ctz(a); }
int size_of(int a) { return __builtin_popcount(a); }
int mask(const string& word) {
    int m=0;
    for (char c : word) { assert(c>='a' && c<'a'+n); m |= 1<<(c-'a'); }
    assert(size_of(m)==int(word.size()));
    return m;
}
Point operator-(Point a, Point b) {
    return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};
}
long long determinant(int t) {
    auto v=parts[t];
    assert(v.size()==4);
    auto d=P[id(v[3])];
    auto a=P[id(v[0])]-d, b=P[id(v[1])]-d, c=P[id(v[2])]-d;
    return a[0]*(b[1]*c[2]-b[2]*c[1])
          +a[1]*(b[2]*c[0]-b[0]*c[2])
          +a[2]*(b[0]*c[1]-b[1]*c[0]);
}
int side(int t,int f) {
    int v=t^f;
    assert(size_of(t)==4 && size_of(f)==3 && size_of(v)==1);
    return size_of(f & (v-1))%2 ? sig[t] : -sig[t];
}

void enumerate(vector<int>& path,int unused,const array<int,n>& graph) {
    int last=path.back();
    if (!unused) {
        if ((graph[id(last)] & 1) && path[1]<last) orders.push_back(path);
        return;
    }
    for (int v : parts[graph[id(last)] & unused]) {
        path.push_back(v);
        enumerate(path, unused^v, graph);
        path.pop_back();
    }
}

State prepare() {
    ifstream in("block.txt"); assert(in);
    for (auto& p : P) for (auto& x : p) {
        in >> x;
        assert(-100 < x && x < 100);
    }
    State start;
    string word;
    for (int i=0; i<41; ++i) { in >> word; start.push_back(mask(word)); }
    sort(start.begin(),start.end());
    assert(set<int>(start.begin(),start.end()).size()==41);
    for (int i=0; i<40; ++i) in>>word; // Target cells and cyclic order.
    string left,right; in>>left>>right;
    assert(left=="mjfe" && right=="ilca");
    for (int m=1; m<lim; ++m)
        for (int s=m; s; s-=lower(s)) parts[m].push_back(lower(s));
    for (int t=0; t<lim; ++t) if (size_of(t)==4) {
        auto d=determinant(t); assert(d);
        sig[t]=d<0 ? -1 : 1;
    }
    array<int,n> graph{};
    for (int f=0; f<lim; ++f) if (size_of(f)==3) {
        int s=0;
        for (int v : parts[(lim-1)^f]) {
            int z=side(f+v,f);
            if (s && z!=s) {s=0;break;}
            s=z;
        }
        if (s) {
            protected_faces.insert(f);
            for (int v : parts[f]) graph[id(v)] |= f^v;
        }
    }
    assert(protected_faces.size()==24);
    for (string s : {left,right}) {
        for (int j : {1,3}) {
            int t=mask(s)^(1<<(s[j]-'a'));
            assert(protected_faces.count(t));
            protected_faces.erase(t);
        }
        for (int v : parts[mask(s)]) graph[id(v)] |= mask(s)^v;
    }
    vector<int> path(1,1);
    enumerate(path,lim-2,graph);
    assert(orders.size()==nc);
    for (size_t j=0;j<orders.size();++j) {
        array<int,n> r{};
        for (int i=0; i<n; ++i) r[id(orders[j][i])]=i;
        for (int f=1;f<lim; ++f) if (size_of(f)==3) {
            const auto& a=parts[f];
            int x=r[id(a[0])], y=r[id(a[1])], z=r[id(a[2])];
            cyclic[f][j]= (x<y)+(y<z)+(z<x)==2;
        }
    }
    for (int q=1;q<lim;++q) if (size_of(q)==5) {
        int s=1;
        for (int v : parts[q]) { if (sig[q-v]==s) odd[q] |= v; s=-s; }
        assert(size_of(odd[q])==2 || size_of(odd[q])==3);
    }
    return start;
}

struct Contact {
    int i,j,f;
    Orders out;
};

struct Test {
    const State& cells;
    vector<Contact> contacts;
    map<int,int> exposed;
    explicit Test(const State& S): cells(S) {
        for (int i=0; i<int(cells.size()); ++i) {
            int t=cells[i];
            for (int v:parts[t]) {
                int f=t-v;
                auto it=exposed.find(f);
                if (it==exposed.end()) {exposed[f]=i;continue;}
                int j=it->second;
                exposed.erase(it);
                assert(side(t,f)==-side(cells[j],f));
                contacts.push_back({j,i,f,side(cells[j],f)>0?cyclic[f]:~cyclic[f]});
            }
        }
    }

    // Simultaneous topological deletion, one bit per possible cyclic order.
    Orders acyclic() const {
        vector<Orders> old(cells.size()), current(cells.size());
        for (size_t step=0; step<cells.size(); ++step) {
            for (auto& x:current) x.set();
            for (const auto& t:contacts) {
                current[t.i] &= old[t.j] | t.out;
                current[t.j] &= old[t.i] | ~t.out;
            }
            if (current==old) break;
            current.swap(old);
        }
        Orders all; all.set();
        for (const auto& x:old) all &= x;
        return all;
    }

    template<class F> void next(F add) const {
        for (auto [f,i] : exposed) if (!protected_faces.count(f)) {
            State a=cells; a.erase(a.begin()+i);
            add(a);
        }
        for (const auto& h:contacts) {
            int t=cells[h.i], u=cells[h.j], q=t|u;
            int group=odd[q];
            if (!(group & (q^t))) group=q^group;
            if (!(group & (q^u))) continue;
            State a=cells;
            int missing=0;
            for (int v:parts[group]) {
                auto pos=lower_bound(a.begin(),a.end(),q-v);
                if (pos==a.end() || *pos!=q-v) {missing=q-v;continue;}
                a.erase(pos);
            }
            if (missing) {
                if (!exposed.count(t&missing) || !exposed.count(u&missing)) continue;
            } else {
                for (int v : parts[q^group]) a.push_back(q-v);
                sort(a.begin(),a.end());
                assert(adjacent_find(a.begin(),a.end())==a.end());
            }
            add(a);
        }
    }
};

void check(State start, int bound) {
    cout<<"orders "<<orders.size()<<" protected "<<protected_faces.size()<<endl;
    set<State> seen{start}, current{start};
    for (int depth=0;depth<=bound; ++depth) {
        size_t acyclic_states=0;
        set<State> next;
        for (const auto& s : current) {
            Test t(s);
            if (t.acyclic().any()) ++acyclic_states;
            if (depth<bound) t.next([&](const State& a) {
                if (seen.insert(a).second) next.insert(a);
            });
        }
        cout<<"steps "<<depth<<" new "<<current.size()
            <<" acyclic "<<acyclic_states<<endl;
        assert(acyclic_states==0);
        current.swap(next);
    }
    cout<<"distinct states "<<seen.size()<<endl;
}

int main() {
    check(prepare(),5);
    ifstream in("regular.txt"); assert(in);
    string word;
    for(int i=0;i<14;++i) in>>word;
    State regular;
    for(int i=0;i<39;++i) { in>>word; regular.push_back(mask(word)); }
    sort(regular.begin(),regular.end());
    check(regular,1);
}
