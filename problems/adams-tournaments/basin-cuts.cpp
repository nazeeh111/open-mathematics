// Exact comparisons for the two three-pivot boundaries. No interval arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <vector>
using namespace std;
using Graph = array<unsigned,11>;
using Profile = array<int64_t,10>;
constexpr unsigned bit(int x) {return 1u<<x;}
struct Symbol {unsigned extra, target;};
struct Boundary {
    int n;
    Graph g{};
    explicit Boundary(bool large): n(large?9:6) {
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
            int a=i/3, b=j/3, d=(j-i+3*n)%3;
            bool forward=a==b ? d==(a==2?2:1) : (a==0 ? d<2 : d==1);
            if(forward)g[i]|=bit(j);else g[j]|=bit(i);
        }
        Graph masks=large ? Graph{218,436,361,146,292,73,282,116,169}
                          : Graph{26,52,41,18,36,9};
        if(g!=masks)abort();
    }

    // Nonempty exterior words are distinguishable. Each has a specified
    // successor in the root and can follow any boundary vertex off the root.
    Graph insert(const vector<Symbol>& words) const {
        auto h=g;
        for(unsigned j=0;j<words.size();++j) {
            for(int i=0;i<n;++i)if(i>=3||(words[j].extra&bit(i)))h[i]|=bit(n+j);
            h[n+j]=bit(words[j].target);
        }
        return h;
    }
    // Cut at the distinguished internal step. Endpoints determine the rotation.
    Profile paths(const vector<Symbol>& words,int mark) const {
        auto h=insert(words);
        int m=n+int(words.size());
        Profile p{};
        for(int i=0;i<3;++i) {
            int j=3*(mark/3)+(i+mark)%3;
            if(!(g[i]&bit(j)))abort();
            auto visit=[&](auto&& self,int u,int goal,unsigned free,int l,int sign)->void {
                if((h[u]&bit(goal)) && (free>>n)==0 && (l>=3||m>n)) p[l]+=sign;
                for(unsigned s=h[u]&free;s;s&=s-1) {
                    int v=__builtin_ctz(s);
                    self(self,v,goal,free^bit(v),l+(v<n),sign);
                }
            };
            unsigned free=(bit(m)-1)^bit(i)^bit(j);
            visit(visit,j,i,free,2,1);
            visit(visit,i,j,free,2,-1);
        }
        return p;
    }
    // Independent recount before and after each reversal by least label.
    Profile count(const Graph& h,int m) const {
        Profile p{};
        for(int root=0;root<n;++root) {
            auto visit=[&](auto&& self,int u,unsigned free,int l)->void {
                if((h[u]&bit(root)) && (free>>n)==0 && l+(m-n)>=3) ++p[l];
                for(unsigned s=h[u]&free;s;s&=s-1) {
                    int v=__builtin_ctz(s);
                    self(self,v,free^bit(v),l+(v<n));
                }
            };
            visit(visit,root,(bit(m)-1)^(bit(root+1)-1),1);
        }
        return p;
    }
    void examine(int mark) const {
        for(int k=0;k<=2;++k) {
            int64_t minimum=INT64_MAX,tail=INT64_MAX,point=INT64_MAX;
            int patterns=0;
            for(int a=0;a<(k?24:1);++a)for(int b=k==2?a:0;b<(k==2?24:1);++b) {
                vector<Symbol> w;
                for(int val:{a,b})if(int(w.size())<k)w.push_back({unsigned(val/3),unsigned(val%3)});
                auto h=insert(w);
                Profile p=paths(w,mark);
                Profile before=count(h,n+k),check{};
                for(int i=0;i<3;++i) {
                    int j=3*(mark/3)+(i+mark)%3;
                    auto after=h;
                    after[i]^=bit(j);after[j]^=bit(i);
                    Profile v=count(after,n+k);
                    for(int s=0;s<=n;++s) check[s]+=before[s]-v[s];
                }
                if(p!=check)abort();
                ++patterns;
                int64_t total=0;
                for(int s=n;s>=0;--s) {
                    total+=p[s];tail=min(tail,total);
                    if(s>=3-k)point=min(point,p[s]);
                }
                minimum=min(minimum,total);
            }
            if((k==0 && (tail < -3 || point < -9)) ||
               (k==1 && (point < 1 || (mark==4 && tail<3))) ||
               (k==2 && point<0)) abort();
            cout<<"core "<<n<<" representative 0->"<<mark<<" runs "<<k<<" patterns "<<patterns
                <<" minimum-total "<<minimum<<" minimum-tail "<<tail
                <<" minimum-single-length "<<point<<endl;
        }
    }
};
int main() {
    for(int mark:{3,4})Boundary(false).examine(mark);
    for(int mark:{6,7})Boundary(true).examine(mark);
}
