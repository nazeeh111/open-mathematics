// clang++ -O3 -std=c++17 tournament_check.cpp -o check && ./check
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
using Graph = array<unsigned, 10>;
int first(unsigned bits) { return __builtin_ctz(bits); }
int size(unsigned bits) { return __builtin_popcount(bits); }

// Count paths from v to end, with allowed internal vertices in freeSet.
int paths(const Graph& out, int v, int end, unsigned freeSet) {
    int total = (out[v] >> end) & 1;
    for (unsigned next = freeSet & out[v]; next; next &= next-1) {
        int w = first(next);
        total += paths(out, w, end, freeSet ^ (1u<<w));
    }
    return total;
}

bool improves(const Graph& out, int v, int w, unsigned all) {
    unsigned middle = all ^ (1u<<v) ^ (1u<<w);
    return paths(out, w, v, middle) > paths(out, v, w, middle)-1;
}

int main() {
    for (int n=3; n<=9; ++n) {
        unsigned all = (1u<<n)-1;
        long long tested=0;
        // Vertex zero has minimum outdegree d. Its out- and in-neighbours
        // each admit an ordering along a directed Hamilton path.
        for (int d=1; d<=(n-1)/2; ++d) {
            Graph out{};
            vector<pair<int,int>> variable;
            for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
                if (i==0) {
                    if (j<=d) out[i] |= 1u<<j;
                    else out[j] |= 1u<<i;
                } else if (j==i+1 && i!=d) out[i] |= 1u<<j;
                else {
                    out[i] |= 1u<<j;
                    variable.emplace_back(i,j);
                }
            }
            for (unsigned k=0;k<(1u<<variable.size());++k) {
                if (k) {
                    auto [v,w] = variable[first(k)];
                    out[v] ^= 1u<<w;
                    out[w] ^= 1u<<v;
                }
                bool minimum=true;
                for (int v=1;v<n;++v) if (size(out[v])<d) minimum=false;
                if (!minimum) continue;
                ++tested;
                bool found=false;
                for (int v=0;v<n && !found;++v)
                    for (unsigned next=out[v];next && !found;next &= next-1)
                        found=improves(out,v,first(next),all);
                if (!found) {
                    cerr << "candidate n=" << n << " outgoing masks:";
                    for (int v=0;v<n;++v) cerr << ' ' << out[v];
                    cerr << '\n';
                    return 1;
                }
            }
        }
        cout << n << ' ' << tested << '\n';
    }
}
