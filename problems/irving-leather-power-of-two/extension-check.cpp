// Exhaust the possible link sizes in the local table. No solver is used.
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <iostream>
using namespace std;

namespace {
int C(int s) { return s*(s-1)/2; }
int cap(int s) { return s==3 ? 2 : C(s); }
int adjacent(int s) { return 2*C(s-1)+2; }

struct Check {
    int s, R, r, n;
    int H[9]{}, x[8]{}, y[8]{}, z[8][8]{}, sum[9]{};
    unsigned long long visited[9]{};
    // Test the two ways to enlarge the link of [a,b+r].
    int cost(int a, int b, int t, int steps, bool right) const {
        int pad=s+a-b-t;
        int q=z[a][b], first=0, running=0;
        for (int j=1; j<=pad+steps; ++j) {
            int k=max(0,j-pad);
            int h=right ? z[a+k][b] : z[a][b-k];
            if (j==1) {
                q=max(q,h-1);
                first=q;
            } else {
                // Ceiling after clipping a negative numerator at zero.
                int p=2*h+2*running+first-j*(3*j-1);
                q=max(q,(max(p,0)+2*j)/(2*j+1));
            }
            running+=q;
        }
        return q;
    }
    bool possible(int i) {
        z[i][i]=x[i];
        for (int j=0;j<i;++j) {
            z[i][j]=z[i-1][j]+x[i]-y[i-1];
            z[j][i]=max(0,z[j][i-1]-x[i-1]+y[i-1]);
        }
        if (z[i][0]>R) return false;
        // A contributor already seen must still be present at i
        // if it occurs at any later start.
        int slack=sum[i+1];
        for (int k=1;k<n-i;++k) {
            int old=x[i];
            for (int a=0;a<=i;++a)
                old=min(old,x[i]-z[a][i]+cap(max(0,s+a-i-k)));
            slack+=min(C(s),R-z[i][0]+old);
            if (slack+H[n-i-k-1]<=H[n]) return false;
        }
        for (int b=i;b>=max(0,i-r);--b) for (int a=min(i,b+r);a>=0;--a) {
            int w=s+a-b, g=z[a][b];
            if (g>cap(w)) return false;
            if (w<=1) continue;
            if (a && b && a<b+r && g+z[a-1][b-1]>adjacent(w)) return false;
            bool found=false;
            for (int t=w;t>=0 && cap(t)>=g;--t) {
                int l=cost(a,b,t,min(b,b+r-a),false);
                int u=cost(a,b,t,i-a,true);
                if (l+u<=2*C(t)) { found=true; break; }
            }
            if (!found) return false;
        }
        return true;
    }
    void visit(int i) {
        assert(i<n); // Even a single surviving complete word invalidates this check.
        ++visited[n];
        int top=min(C(s),R);
        if (i) top=min(top,adjacent(s)-x[i-1]);
        for (int a=top;a>=0;--a) {
            sum[i+1]=sum[i]+a;
            if (sum[i+1]+H[n-i-1]<=H[n]) break;
            bool exceeds=false;
            for (int j=0;j<=i;++j)
                if (i+1-j<n && sum[i+1]-sum[j]>H[i+1-j]) exceeds=true;
            if (exceeds) continue;
            x[i]=a;
            if (i==0) {
                if (possible(i)) visit(i+1);
                continue;
            }
            int prev=x[i-1];
            int lo=max({0,a+prev-C(s+1),z[i-1][0]+a-R});
            int hi=min({a,prev,C(s-1),adjacent(s)-1-max(a,prev)});
            if (i>1) hi=min(hi,adjacent(s-1)-y[i-2]);
            for (int b=lo;b<=hi;++b) {
                y[i-1]=b;
                if (possible(i)) visit(i+1);
            }
        }
    }
    void run() {
        for (n=1;n<=s+1;++n) {
            assert(cin>>H[n] && H[n]>=0 && H[n]<=n*C(s));
            visit(0);
        }
        printf("%d %d",s,R);
        for (int j=1;j<=s+1;++j) printf(" %llu",visited[j]);
        puts("");
        fflush(stdout);
    }
};
}
int main() {
    for (int s=5;s<=7;++s) for (int R=0;R<=55;++R) {
        int a,b;
        assert(cin>>a>>b && a==s && b==R);
        Check{s,R,9-s,0}.run();
    }
    cin>>ws;
    assert(cin.eof());
}
