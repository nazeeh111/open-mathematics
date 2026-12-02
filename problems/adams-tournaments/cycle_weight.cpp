// Search for a failure of choosing an edge with weight equal to its cycle count.
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
using namespace std;

using Rows = array<unsigned,14>;
using Counts = array<array<int64_t,14>,14>;

void extend(const Rows& rows, Counts& paths, int root, int last, unsigned free) {
    for (unsigned next=rows[last]&free; next; next&=next-1) {
        int w=__builtin_ctz(next);
        ++paths[root][w];
        extend(rows,paths,root,w,free^(1u<<w));
    }
}

int main() {
    mt19937 generator(5951);
    for (int n=5;n<=14;++n) {
        for (int trial=0;trial<30000;++trial) {
            Rows rows{};
            // Vary the probability of respecting the label order.
            int threshold=1+trial%16;
            for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
                if (int(generator()%17)<threshold) rows[i]|=1u<<j;
                else rows[j]|=1u<<i;
            }
            Counts p{};
            for(int s=0;s<n;++s) extend(rows,p,s,s,((1u<<n)-1)^(1u<<s));
            __int128 drift=0;
            int64_t weight=0;
            for (int a=0;a<n;++a) for(int b=0;b<n;++b) if(rows[a]>>b&1) {
                auto lost=p[b][a], gain=p[a][b]-1;
                weight+=lost;
                drift+=(__int128)lost*(gain-lost);
            }
            if (weight && drift>=0) {
                cout << n << ' ' << trial << " rows";
                for(int a=0;a<n;++a) cout << ' ' << rows[a];
                cout << endl;
                return 0;
            }
        }
        cout << "finished " << n << endl;
    }
}
