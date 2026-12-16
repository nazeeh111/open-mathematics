// Read the products of single path states and the families of records
// prepared by replay.py. Test every prescribed ordered product using
// Boolean matrices on sets of states. No generation code is used here.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Enable assertions.
#endif

using namespace std;
using Bits=__uint128_t;

Bits readMask(int count) {
    uint64_t hi,lo;
    assert(cin >> hi >> lo);
    Bits m=(Bits(hi)<<64)|lo;
    assert(count==128 || (m>>count)==0);
    return m;
}

struct Family {
    vector<Bits> sets;
    vector<vector<int>> indices;
    void read(int count) {
        int size;
        assert(cin >> size && size>0);
        for (int i=0; i<size; ++i) {
            Bits m=readMask(count);
            assert(m);
            sets.push_back(m);
        }
        sort(sets.begin(),sets.end());
        for (Bits s:sets) {
            vector<int> used;
            for (int i=0; i<count; ++i)
                if ((s>>i)&1) used.push_back(i);
            indices.push_back(used);
        }
    }

    bool accepts(Bits result,Bits& witness) const {
        if (witness && !(witness&~result)) return true;
        for (Bits m:sets) {
            if (m>result) break;
            if (!(m&~result)) {
                witness=m;
                return true;
            }
        }
        return false;
    }
};

Bits table[2][128][128];

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int count,classes;
    assert(cin>>count>>classes);
    assert(0<count && count<=128 && classes>0);
    for (auto& op:table) for (int i=0; i<count; ++i)
        for (int j=0; j<count; ++j)
            op[i][j]=readMask(count);
    vector<Family> family(classes);
    for (auto& r:family) r.read(count);
    long long total[2]{};
    while (true) {
        int x,y,z,op;
        assert(cin>>x);
        if (x==-1) break;
        assert(cin>>y>>z>>op && (op==0 || op==1));
        auto& target=family.at(z);
        for (const auto& a:family.at(x).indices) {
            array<Bits,128> partial{};
            for (int i:a) for (int j=0; j<count; ++j)
                partial[j]|=table[op][i][j];
            Bits witness=0;
            for (const auto& b:family.at(y).indices) {
                Bits out=0;
                for (int j:b) out|=partial[j];
                assert(target.accepts(out,witness));
                ++total[op];
            }
        }
    }
    long long p,q;
    assert(cin>>p>>q);
    assert(p>0 && q>0 && total[0]==p && total[1]==q);
    cin>>ws;
    assert(cin.eof());
}
