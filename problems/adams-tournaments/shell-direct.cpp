// Directly count every reversal of a completion used as a test.
constexpr int n=14;
#include "marked-direct.hpp"

int main() {
    G g{994,1796,1289,1539,15,2782,5534,11038,5688,11348,6321,12639,8895,1407};
    for(int i=0;i<n;i++) {
        assert(g[i]<bit(n) && !(g[i]&bit(i)));
        for(int j=0;j<i;j++) assert(((g[i]>>j)^(g[j]>>i))&1);
    }
    auto base=countCycles(g);
    auto p=paths(g);
    cout<<"base "<<base<<" rows";
    for(unsigned row:g) cout<<" "<<row;
    cout<<"\n";
    int decrease=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(g[i]&bit(j)) {
        G h=g;
        h[i]^=bit(j);
        h[j]^=bit(i);
        auto after=countCycles(h);
        assert(after+1+p[j][i]==base+p[i][j]);
        cout<<i<<" "<<j<<" "<<after<<"\n";
        decrease+=after<base;
    }
    assert(decrease>0);
    cout<<"decreasing "<<decrease<<"\n";
}
