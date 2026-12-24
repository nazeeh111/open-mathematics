// Exact independent lower bound for each half set, via the inverse Frobenius
// norm of the off-diagonal block of the symmetric conference matrix.
// Usage: cross PRIME MASKS [SHORTLIST_LENGTH]. No floating-point operations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Z=__int128;
using M=std::uint64_t;
void need(bool b,const char *msg){if(!b)throw std::runtime_error(msg);}
std::string decimal(Z a){
    if(!a)return "0";
    std::string r;
    while(a>0){r=char('0'+int(a%10))+r;a/=10;}
    return r;
}
// Use continued fractions instead of overflowing cross products.
bool less_ratio(Z a,Z b,Z c,Z d){
    for(;;){
        if(a/b!=c/d)return a/b<c/d;
        a%=b;c%=d;
        if(!a || !c)return a<c;
        Z t=b;b=c;c=t;
        t=a;a=d;d=t;
    }
}
struct Bound {
    M mask;
    Z num,den;
    bool operator<(const Bound& y)const{
        if(less_ratio(num,den,y.num,y.den))return true;
        if(less_ratio(y.num,y.den,num,den))return false;
        return mask<y.mask;
    }
};
struct Cross{
    int p,m;
    int val[38][38]{};
    explicit Cross(int q):p(q),m((p+1)/2){
        int chi[38]{};
        for(int i=1;i<p;i++)chi[i]=-1;
        for(int i=1;i<p;i++)chi[i*i%p]=1;
        for(int i=0;i<=p;i++)for(int j=0;j<=p;j++)
            val[i][j]=i==j?0:(i==p||j==p?1:chi[(i+p-j)%p]);
        for(int i=0;i<=p;i++)for(int j=0;j<=p;j++){
            int t=0;
            for(int k=0;k<=p;k++)t+=val[i][k]*val[k][j];
            need(t==(i==j?p:0),"conference identity failed");
        }
    }
    Bound compute(M s)const{
        need((s>>(p+1))==0 && __builtin_popcountll(s)==m,"half set");
        int left[19]{},right[19]{};
        int l=0,r=0;
        for(int i=0;i<=p;i++){
            if ((s>>i)&1)left[l++]=i;else right[r++]=i;
        }
        std::array<std::array<std::int64_t,38>,19> a{};
        for(int i=0;i<m;i++){
            for(int j=0;j<m;j++)a[i][j]=val[left[i]][right[j]];
            a[i][i+m]=1;
        }
        // Fraction-free Gauss-Jordan on [Y|I]. Values are checked before narrowing.
        constexpr Z limit=Z(1)<<45;
        Z prev=1;
        for(int k=0;k<m;k++){
            int h=k;
            while(h<m && !a[h][k])h++;
            need(h<m,"singular cross block");
            if(h!=k)std::swap(a[h],a[k]);
            Z pivot=a[k][k];
            for(int i=0;i<m;i++)if(i!=k){
                Z v=a[i][k];
                for(int j=k+1;j<2*m;j++){
                    Z t=pivot*a[i][j]-v*a[k][j];
                    Z q=t/prev;
                    need(q*prev==t && -limit<q && q<limit,"elimination bound");
                    a[i][j]=std::int64_t(q);
                }
                a[i][k]=0;
            }
            prev=pivot;
        }
        Z norm2=0;
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            // Check Y times the candidate numerator of the inverse.
            Z t=0;
            for(int k=0;k<m;k++) t+=Z(val[left[i]][right[k]])*a[k][m+j];
            need(t==(i==j?prev:0),"inverse identity failed");
            norm2+=Z(a[i][m+j])*a[i][m+j];
        }
        return Bound{s,prev*prev,2*p*norm2};
    }
};
int main(int argc,char**argv)try{
    need(argc==3 || argc==4,"usage: cross PRIME MASKS [SHORTLIST_LENGTH]");
    int p=std::stoi(argv[1]);
    need(p==5 || p==13 || p==17 || p==29 || p==37,"unsupported prime");
    Cross test(p);
    int keep=argc==4?std::stoi(argv[3]):32;
    need(keep>0 && keep<=1000000,"shortlist length");
    std::ifstream f(argv[2]);
    need(f.good(),"input");
    std::vector<Bound> best;
    std::size_t total=0;
    M s=0;
    while(f>>s){
        auto b=test.compute(s);
        ++total;
        if(best.size()<std::size_t(keep+1) || b<best.back()){
            best.insert(std::lower_bound(best.begin(),best.end(),b),b);
            if(best.size()>std::size_t(keep+1))best.pop_back();
        }
    }
    need(total && f.eof(),"mask data");
    std::cout<<p<<" "<<total<<" "<<keep<<"\n";
    for(const auto &b:best)
        std::cout<<b.mask<<" "<<decimal(b.num)<<" "<<decimal(b.den)<<"\n";
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
