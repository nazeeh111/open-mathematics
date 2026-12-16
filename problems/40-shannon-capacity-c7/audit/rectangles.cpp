// Check every union in the two Truth Mines grammars and their common
// physical input.  Treat a change of source in a mixed shape as a
// possible collision.  No symbolic equality between shapes is assumed.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error The replay requires assertions
#endif

using namespace std;
struct Shape {
    int width, n;
    vector<unsigned char> close;
    bool hit(int x, int y) const {
        return close[size_t(x)*n+y] != 0;
    }
};
using Term = pair<int,int>;
using State = vector<Term>;
int main() {
    int total;
    cin >> total;
    assert(cin && total>0 && total<=200);
    vector<Shape> data;
    for(int k=0; k<total; ++k) {
        int width,n,left,right;
        string kind;
        cin >> kind >> width >> n >> left >> right;
        assert(cin && 0<width && width<=700 && 0<n && n<10000);
        const bool base=kind=="letter", product=kind=="product";
        if (base) assert(width==1);
        else if (product) {
            assert(0<=left && left<k && 0<=right && right<k);
            assert(width==data[left].width+data[right].width);
        } else assert(kind=="mixed");
        vector<State> states(n);
        for(auto &s:states) {
            int terms;
            cin>>terms;
            assert(cin && 0<=terms && terms<10000);
            s.resize(terms);
            for(auto &[x,y]:s) {
                cin>>x>>y;
                assert(cin && x>=0 && y>=0);
                if(base) assert(x<7 && y==0);
                else if(product) assert(x<data[left].n && y<data[right].n);
                else assert(x<k && data[x].width==width && y<data[x].n);
            }
        }
        auto touches=[&](Term a,Term b) {
            auto [x,y]=a;
            auto [u,v]=b;
            if (base) {
                int r=abs(x-u);
                return r<=1 || r==6;
            }
            if (product) return data[left].hit(x,u) && data[right].hit(y,v);
            return x!=u || data[x].hit(y,v);
        };
        Shape current{width,n,vector<unsigned char>(size_t(n)*n)};
        long long test=0, pairs=0;
        for(int i=0;i<n;i++) {
            const State &s=states[i];
            for(size_t p=0;p<s.size();p++) for(size_t q=0;q<p;q++) {
                test++;
                if(touches(s[p],s[q])) {
                    cerr<<"conflict in shape "<<k<<" state "<<i<<" terms "<<q<<" "<<p<<endl;
                    return 1;
                }
            }
            for(int j=0;j<=i;j++) {
                bool close=false;
                for(Term a:s) {
                    for(Term b:states[j]) if(touches(a,b)) {close=true; break;}
                    if(close)break;
                }
                if(close) {
                    current.close[size_t(i)*n+j]=current.close[size_t(j)*n+i]=1;
                    pairs++;
                }
            }
        }
        data.push_back(std::move(current));
        cout<<k<<" "<<width<<" "<<n<<" "<<test<<" "<<pairs<<"\n";
    }
    string extra;
    assert(!(cin>>extra));
}
