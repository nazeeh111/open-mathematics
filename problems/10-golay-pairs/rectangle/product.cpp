/*
 Independent bounded controls for the product theorem and counts.
 C++17, no inputs or libraries beyond the standard library.
*/
#ifdef NDEBUG
#error Run with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Row = std::vector<int>;
using Pair = std::pair<Row,Row>;
using Family = std::set<Pair>;

// Independent recheck of every surviving pair at all vector lags.
bool norm(const Pair& z, int d, int q, int center, int modulus=0) {
    const int n = d*q;
    const auto& [a,b] = z;
    assert(int(a.size()) == n && int(b.size()) == n);
    for(int dx=1-d; dx<d; ++dx) for(int dy=1-q; dy<q; ++dy) {
        int s = 0;
        for(int i=std::max(-dx,0); i<std::min(d-dx,d); ++i)
            for(int j=std::max(-dy,0); j<std::min(q-dy,q); ++j) {
                int k = i*q+j, l=k+dx*q+dy;
                s += a[k]*a[l]+b[k]*b[l];
            }
        if(dx==0 && dy==0) s -= center;
        if(modulus ? s%modulus!=0 : s!=0) return false;
    }
    return true;
}
void check(const Pair& z, int d, int q) {
    for(int v : z.first) assert(v==1 || v==-1);
    for(int v : z.second) assert(v==1 || v==-1);
    assert(norm(z,d,q,2*d*q));
}

struct Lag { uint32_t sites; int offset, count; };
using Sig = std::array<signed char,38>;
struct Item { Sig sig; uint32_t bits; };
Row word(int n, uint32_t bits, int phase) {
    Row a(n);
    for(int i=0;i<n;++i) a[i] = phase * (1 - 2*int((bits>>i)&1));
    return a;
}

// Match full autocorrelation vectors against their negatives.  The sole
// reduction fixes each array's initial sign and restores every choice below.
Family raw(int d, int q) {
    const int n=d*q;
    assert(n>=2 && n<=20);
    std::vector<Lag> lags;
    for(int i=0;i<d;++i) for(int j=(i?1-q:1);j<q;++j) {
        uint32_t mask=0;
        for(int x=0;x+i<d;++x) for(int y=0;y<q;++y)
            if(0<=y+j && y+j<q) mask |= 1u<<(x*q+y);
        lags.push_back({mask,i*q+j,__builtin_popcount(mask)});
    }
    assert(lags.size() <= Sig{}.size());
    std::vector<Item> rows(1u<<(n-1));
    for(size_t a=0; a<rows.size(); ++a) {
        const uint32_t bits = uint32_t(a)<<1;
        auto& r=rows[a];
        r.bits=bits;
        r.sig.fill(0);
        size_t k=0;
        for(auto L : lags) {
            auto mismatch = (bits^(bits>>L.offset))&L.sites;
            r.sig[k++] = L.count - 2*__builtin_popcount(mismatch);
        }
    }
    std::sort(rows.begin(),rows.end(),[](const auto& a,const auto& b){return a.sig<b.sig;});
    Family out;
    size_t right=rows.size();
    for(size_t left=0; left<rows.size(); ) {
        Sig target=rows[left].sig;
        size_t top=left+1;
        while(top<rows.size() && rows[top].sig==target) ++top;
        for(auto& v : target) v=-v;
        while(right && rows[right-1].sig>target) --right;
        size_t lo=right;
        while(lo && rows[lo-1].sig==target) --lo;
        for(size_t a=left;a<top;++a) for(size_t b=lo;b<right;++b)
            for(int t : {-1,1}) for(int u : {-1,1}) {
                Pair p={word(n,rows[a].bits,t),word(n,rows[b].bits,u)};
                check(p,d,q);
                bool fresh=out.insert(p).second;
                assert(fresh);
            }
        left=top;
    }
    std::cout << "raw " << d << "x" << q << " initial-positive arrays=" << rows.size()
              << " ordered pairs=" << out.size() << "\n";
    return out;
}

Pair recover(const Row& c,const Row& z) {
    const int n=int(c.size());
    Row x(n),y(n);
    for(int k=0;k<n;++k) {
        x[k]=c[k]+z[n-1-k];
        y[k]=c[k]-z[n-1-k];
    }
    return {x,y};
}
Pair build(const Pair& inner,const Pair& outer) {
    const auto& [a,b]=inner;
    const auto& [u,v]=outer;
    const int d=int(u.size()), q=int(a.size()), n=d*q;
    Row c(n),z(n);
    for(int j=0;j<q;++j) {
        int m=(a[j]+b[j])/2, t=(a[q-1-j]-b[q-1-j])/2;
        int h=(m+t)/2, k=(m-t)/2;
        for(int i=0;i<d;++i) {
            int p=(u[i]+v[i])/2, s=(u[i]-v[i])/2;
            int pstar=(u[d-1-i]+v[d-1-i])/2, sstar=(u[d-1-i]-v[d-1-i])/2;
            int e=h*p-k*sstar, f=h*s+k*pstar;
            c[i*q+j]=e+f;
            z[i*q+j]=e-f;
        }
    }
    Pair ans=recover(c,z);
    const auto& [x,y]=ans;
    for(int i=0;i<d;++i) for(int j=0;j<q;++j) {
        assert((x[i*q+j]==y[i*q+j]) == (a[j]==b[j]));
        assert((x[i*q+j]==y[n-1-i*q-j]) == (u[i]!=v[i]));
    }
    return ans;
}

void products(int d,int q,const Family& inner,const Family& outer,const Family* brute) {
    std::map<Pair,int> freq;
    for(const auto& a : inner) for(const auto& b : outer) ++freq[build(a,b)];
    Family both;
    for(const auto& kv : freq) {
        auto p=kv.first;
        assert(kv.second==4);
        for(int turn=0;turn<2;++turn) {
            check(p,d,q);
            check(p,1,d*q);
            bool fresh=both.insert(p).second;
            assert(fresh);
            std::reverse(p.second.begin(),p.second.end());
        }
    }
    assert(4*freq.size()==inner.size()*outer.size());
    assert(both.size()==2*freq.size());
    if(brute) assert(*brute==both);
    std::cout << "product " << d << "x" << q << " inputs=" << inner.size()*outer.size()
              << " one orientation=" << freq.size() << " both=" << both.size()
              << (brute?" exact raw match":" construction only") << "\n";
}

int equal_width(const Pair& p) {
    const auto& [a,b]=p;
    int n=int(a.size()), prev=0, width=0;
    for(int i=1;i<=n;++i) {
        if(i==n || (a[i]==b[i])!=(a[i-1]==b[i-1])) {
            if(width && i-prev!=width) return 0;
            width=i-prev;
            prev=i;
        }
    }
    return width;
}

// Place the two arrays on occupied runs and test both phases directly.
Family expand_runs(const Family& rect,int d,int h) {
    const int n=2*d*h;
    Family out;
    for(const auto& [a,b] : rect) {
        Row c(n),z(n);
        for(int i=0;i<d;++i) for(int j=0;j<h;++j) {
            c[2*i*h+j]=a[i*h+j]; z[2*i*h+j]=b[i*h+j];
        }
        auto p=recover(c,z);
        for(int phase=0;phase<2;++phase) {
            check(p,1,n);
            assert(equal_width(p)==h);
            bool fresh=out.insert(p).second;
            assert(fresh);
            for(auto& v:p.second) v=-v;
        }
    }
    assert(out.size()==2*rect.size());
    std::cout << "run embedding n=" << n << " h=" << h << " count=" << out.size() << "\n";
    return out;
}

// The nonidentity y factor J5 is split between S and T.  This case
// deliberately passes the two binary identities before the norm test.
void split_example() {
    const int n=20;
    Row s(n),t(n),u(n),v(n);
    for(int i=0;i<2;++i) for(int j=0;j<10;++j) {
        int k=i*10+j;
        s[k]=j<5;
        t[k]=(!i && j%5<4)||(i && j%5==0);
        u[k]=s[k] && !t[k]; v[k]=s[k] && t[k];
    }
    int wt=0;
    for(int k=0;k<n;++k) {
        assert(s[k]+s[n-1-k]==1 && t[k]+t[n-1-k]==1);
        assert(t[k]==u[n-1-k]+v[k]);
        wt+=v[k];
    }
    assert(wt==5);
    Row poly(3*19);
    for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        poly[(i/10+j/10)*19+(i%10+j%10)] ^= (s[i]&t[j])^v[j];
    for(int x:poly) assert(x==0);
    int mod4=0, exact=0;
    for(int m=0;m<1024;++m) {
        Pair ef={Row(n),Row(n)};
        int l=0;
        for(int k=0;k<n;++k) if(s[k]) {
            int e=1-2*((m>>l++)&1);
            ef.first[k]=u[k]*e;
            ef.second[k]=v[k]*e;
        }
        assert(l==10);
        mod4+=norm(ef,2,10,10,4);
        exact+=norm(ef,2,10,10);
    }
    assert(!mod4 && !exact);
    std::cout << "split 2x10 binary identities and odd weight pass; signings=1024 mod4="
              << mod4 << " exact=" << exact << "\n";
}
int main() {
    std::map<int,Family> g;
    for(int q : {2,4,6,8,10,20}) g[q]=raw(1,q);
    Family r22=raw(2,2), r26=raw(2,6), r62=raw(6,2);
    Family r2a=raw(2,10), ra2=raw(10,2), r45=raw(4,5), r54=raw(5,4);
    products(2,2,g[2],g[2],&r22);
    products(2,6,g[6],g[2],&r26);
    products(6,2,g[2],g[6],&r62);
    products(2,10,g[10],g[2],&r2a);
    products(10,2,g[2],g[10],&ra2);
    products(10,10,g[10],g[10],nullptr);
    assert(g[2].size()==8 && g[10].size()==128 && g[20].size()==1088);
    assert(r45.empty() && r54.empty());
    Family by_runs=expand_runs(g[4],4,1);
    by_runs.merge(expand_runs(r22,2,2));
    by_runs.merge(expand_runs(g[4],1,4));
    Family direct;
    for(const auto& z:g[8]) if(equal_width(z)) direct.insert(z);
    assert(by_runs==direct);
    std::cout << "equal runs n=8 exact raw match=" << direct.size() << "\n";
    expand_runs(g[20],20,1);
    expand_runs(ra2,10,2);
    expand_runs(r54,5,4);
    expand_runs(r45,4,5);
    expand_runs(r2a,2,10);
    expand_runs(g[20],1,20);
    split_example();
    int rem=1;
    for(int j=0;j<390;++j) rem=(rem*2)%4225;
    assert(rem==4224);
    std::cout << "2^390 mod 4225=" << rem << "\nAll checks passed.\n";
}
