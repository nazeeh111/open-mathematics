// All simple paths from each vertex, sorted by number of used vertices.
// Input lines contain an order n<=19 and n binary masks in decimal.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Count=uint64_t;
using Mask=unsigned;
Mask bit(int i){ return 1u<<i; }
int first(Mask m){ return __builtin_ctz(m); }

int main() {
    int n;
    while(cin>>n) {
        assert(3<=n && n<=19);
        vector<Mask> rows(n);
        for(auto& x: rows){ cin>>x; assert(cin && x<bit(n)); }
        for(int r=0;r<n;r++){
            assert(!(rows[r]&bit(r)));
            // In this pass give r the final index and omit its bit.
            int m=n-1;
            vector<int> id;
            for(int i=0;i<n;i++) if(i!=r) id.push_back(i);
            id.push_back(r);
            vector<Mask> adj(n);
            for(int i=0;i<n;i++) for(int j=0;j<m;j++)
                if(rows[id[i]]&bit(id[j])) adj[i]|=bit(j);
            vector<Count> paths(bit(m)*m);
            Count count[19][20]{};
            for(int i=0;i<m;++i) if(adj[m]&bit(i)) paths[bit(i)*m+i]=1;
            for(Mask s=1;s<bit(m);s++) {
                int length=__builtin_popcount(s)+1;
                for(Mask w=s;w;w&=w-1){
                    int i=first(w); auto mass=paths[s*m+i];
                    if(!mass) continue;
                    count[i][length]+=mass;
                    for(Mask t=adj[i]&~s;t;t&=t-1){
                        int j=first(t);
                        paths[(s|bit(j))*m+j]+=mass;
                    }
                }
            }
            for(int i=0;i<m;i++) {
                cout<<r<<' '<<id[i];
                for(int l=2;l<=n;l++) cout<<' '<<count[i][l];
                cout<<'\n';
            }
        }
        cout<<flush;
    }
    assert(cin.eof());
}
