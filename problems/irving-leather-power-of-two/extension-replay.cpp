// Alternative check using cumulative arrivals B and departures E.
// Compile as C++17. Input is the same table as for extension-check.cpp.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;

namespace {
int capacity(int k) { return k==3 ? 2 : k*(k-1)/2; }
int pair_limit(int k) { return (k-1)*(k-2)+2; }
using Row = array<int,9>;

struct Replay {
    int s, r, n, R;
    Row H, B{}, E{};
    unsigned long long count=0;

    int floor_size(int a,int b) const { return max(0,B[a]-E[b]); }

    bool charge(int a,int b,int t,int end) const {
        int q=floor_size(a,b), pad=s+a-b-t;
        int left=min(b,b+r-a),right=min(end,b+r)-a;
        int room=t*(t-1);
        for (int side=0;side<2;++side) {
            int u=q, first=0, partial=0;
            for (int i=1;i<=pad+(side?right:left);++i) {
                int shift=max(0,i-pad);
                int w=side ? floor_size(a+shift,b) : floor_size(a,b-shift);
                if (i==1) {
                    while (u+1<w) ++u;
                    first=u;
                } else {
                    while ((2*i+1)*u+i*(3*i-1)<2*w+2*partial+first) ++u;
                }
                partial+=u;
                if (u>room) return false;
            }
            room-=u;
        }
        return room>=0;
    }
    bool cells(int end) const {
        for (int b=end;b>=max(0,end-r);--b) {
            for (int a=0;a<=end;++a) {
                int k=s+a-b, q=floor_size(a,b);
                if (capacity(k)<q) return false;
                if (k<=1) continue;
                if (a && b && a<b+r && q+floor_size(a-1,b-1)>pair_limit(k))
                    return false;
                int t=k;
                while (t>=0 && capacity(t)>=q && !charge(a,b,t,end)) --t;
                if (t<0 || capacity(t)<q) return false;
            }
        }
        return true;
    }
    void extend(int i,int score) {
        assert(i<n);
        ++count;
        int entered=i ? B[i-1] : 0;
        int gone=i ? E[i-1] : 0;
        for (int e=gone;e<=entered;++e) {
            E[i]=e;
            int lo=max(entered,e+H[n]+1-score-H[n-i-1]);
            int hi=min(R,e+capacity(s));
            if (i) {
                int last=entered-gone, meet=entered-e;
                if (meet>capacity(s-1) || last+meet>=pair_limit(s)) continue;
                hi=min({hi,e+pair_limit(s)-last,e+pair_limit(s)-1-meet,
                        gone+capacity(s+1)});
                if (i>=2 && meet+B[i-2]-gone>pair_limit(s-1)) continue;
            }
            int tail=0;
            for (int j=i-1;j>=0;--j) {
                tail+=B[j]-E[j];
                if (i-j+1<n) hi=min(hi,e+H[i-j+1]-tail);
            }
            for (int b=lo;b<=hi;++b) {
                B[i]=b;
                int value=score+b-e;
                int bound=value;
                bool prune=false;
                for (int j=i+1;j<n;++j) {
                    int cap=capacity(s);
                    for (int h=0;h<=i;++h)
                        cap=min(cap,R-B[h]+capacity(s+h-j));
                    bound+=cap;
                    if (bound+H[n-1-j]<=H[n]) { prune=true; break; }
                }
                if (!prune && cells(i)) extend(i+1,value);
            }
        }
    }
};
}

int main() {
    for (int s=5;s<=7;++s) {
        Row H[56]{};
        for (int R=0;R<56;++R) {
            int w,z;
            assert(cin>>w>>z && w==s && z==R);
            for (int i=1;i<=s+1;++i) {
                int& h=H[R][i];
                assert(cin>>h && h>=0 && h<=i*capacity(s));
                if (R) assert(H[R-1][i]<=h);
            }
        }
        for (int n=1;n<=s+1;++n) {
            int tests=0;
            unsigned long long total=0;
            // The same bound at a larger R applies to every smaller budget.
            for (int R=55;R>=0;--R) {
                if (R<55 && H[R+1][n]==H[R][n]) continue;
                Replay run{s,9-s,n,R,H[R]};
                run.extend(0,0);
                ++tests;
                total+=run.count;
            }
            cout<<"support "<<s<<" length "<<n<<" budgets "<<tests
                <<" prefixes "<<total<<endl;
        }
    }
    cin>>ws;
    assert(cin.eof());
}
