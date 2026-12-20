// A second count of every single reversal by differentiating a rooted
// cycle polynomial. Includes the two-step term, then removes it explicitly.
#ifdef NDEBUG
#error assertions required
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using I = std::int64_t;
using U = unsigned;
int low(U x) { return __builtin_ctz(x); }
int main() {
    int cases=0,checked=0;
    std::string word;
    while (std::cin >> word) {
        if (word!="order") { std::getline(std::cin,word); continue; }
        int n;
        std::cin>>n;
        assert(n==19+(cases!=0));
        std::getline(std::cin, word);
        std::cin>>word;
        assert(word=="rows");
        std::vector<U> w(n);
        for (auto &r:w) std::cin>>r;
        for (int i=0;i<n;i++) {
            assert(!(w[i]&(1u<<i)) && w[i]<(1u<<n));
            for (int j=0;j<i;j++)
                assert(((w[i]>>j)^(w[j]>>i))&1);
        }
        I base;
        std::cin>>word;
        assert(word=="scores");
        for (U r:w) {int d;std::cin>>d;assert(d==__builtin_popcount(r));}
        std::cin>>word>>base;
        assert(word=="cycles");
        I C=0, grad[20][20]={};
        // Rank the labels in reverse order. Each oriented cyclic word has
        // a unique maximum r. The other letters are from [0,r).
        for (int r=n-1;r>=1;r--) {
            const U end=1u<<r;
            std::vector<I> f(end*r), z(end*r);
            for (int i=0;i<r;i++) f[(1u<<i)*r+i]=(w[r]>>i)&1;
            for (U s=1;s<end;s++) for (U t=s;t;t&=t-1) {
                int i=low(t);
                I a=f[s*r+i];
                if ((w[i]>>r)&1) C+=a;
                grad[i][r]+=a;
                for (U m=(end-1)&w[i]&~s;m;m&=m-1) {
                    int j=low(m);
                    f[(s|(1u<<j))*r+j]+=a;
                }
            }
            // z records the number of completions from any putative state,
            // including states with no actual prefixes.
            for (U s=end-1;s;s--) for (U t=s;t;t&=t-1) {
                int i=low(t);
                I b=(w[i]>>r)&1;
                for (U m=(end-1)^s;m;m&=m-1) {
                    int j=low(m);
                    I e=z[(s|(1u<<j))*r+j];
                    grad[i][j]+=f[s*r+i]*e;
                    if ((w[i]>>j)&1) b+=e;
                }
                z[s*r+i]=b;
                if (s==(1u<<i)) grad[r][i]+=b;
            }
        }
        assert(C==base);
        std::getline(std::cin,word);
        std::getline(std::cin,word);
        U seen[20]={};
        int count=0;
        for (int t=0;t<n*(n-1)/2;t++) {
            int i,j;
            I f,b,d,c;
            std::cin>>i>>j>>f>>b>>d>>c;
            assert(std::cin && 0<=i && i<n && 0<=j && j<n);
            assert(!((seen[i]>>j)&1) && ((w[i]>>j)&1));
            seen[i]|=1u<<j;
            assert(f==grad[j][i] && b==grad[i][j]);
            // Only the term of length two uses both variables. It would
            // spuriously contribute a created cycle along a present arc.
            assert(d==grad[j][i]-grad[i][j]-1 && c==C+d);
            count+=c<C;
            ++checked;
        }
        assert(count>0);
        std::cout<<"case "<<cases++<<" cycles "<<C<<" decreasing "<<count<<std::endl;
    }
    assert(cases==3 && checked==551);
    std::cout<<checked<<" single reversals matched\n";
}
