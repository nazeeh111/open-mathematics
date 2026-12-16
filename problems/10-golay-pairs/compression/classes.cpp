// Independent arithmetic-progression search for odd half-lengths.
// Build the occupied classes first, then enumerate every selection on
// their single partial class. Test characteristic-two univariate
// projections and solve the original edge-incidence equations.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {
using W=std::uint64_t;
using U=__uint128_t;
constexpr int LIMIT=257;
int high(U x){return x>>64?127-__builtin_clzll(W(x>>64)):63-__builtin_clzll(W(x));}
int low(U x){return W(x)?__builtin_ctzll(W(x)):64+__builtin_ctzll(W(x>>64));}
W rev(W x){
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    W r=0;for(int j=0;j<64;j++){r=r*2+(x&1);x>>=1;}return r;
#endif
}
// Remove powers of the indeterminate after each binary subtraction.
bool unit(U x){
    if(x==0)return false;
    int n=high(x)+1;
    U y=(U(rev(W(x)))<<64)|rev(W(x>>64));
    y>>=128-n;
    x>>=low(x);
    while(x!=1&&y!=1){
        if(x<y)std::swap(x,y);
        x^=y;
        if(!x)return false;
        x>>=low(x);
    }
    return true;
}

struct Projection {U fixed; int shift;};

bool incidence(int m,const std::vector<int>& s){
    assert(s.size()==size_t(m));
    using Row=std::bitset<LIMIT+1>;
    std::array<Row,LIMIT+1> piv{};
    std::array<Row,2*LIMIT> eq{};
    for(int i=0;i<m;i++){
        for(int j=0;j<i;j++){
            Row& q=eq[s[i]-s[j]];
            q.flip(i+1);q.flip(j+1);q.flip(0);
        }
    }
    // Color 0 may be prescribed.
    for(int d=2*m-1;d>0;d--){
        Row w=eq[d];
        for(int j=m;j>=2;j--)if(w[j]){
            if(!piv[j][j]){piv[j]=w;w.reset();break;}
            w^=piv[j];
        }
        if(w[0])return false;
    }
    return true;
}

struct Counts {
    W raw=0,vertical=0,projected=0,hits=0;
    void test(int m,int d,int l){
        int r=d/2,h=(2*m-1+d)/(2*d);
        assert(0<h&&2*h<64);
        W n=(W(1)<<h)-1;
        raw+=n;
        std::vector<int> full,partial;
        std::vector<int> j(2*m),i(2*m);
        int t=1;
        while(t*l%d!=1)t++;
        if(t>r)t-=d;
        // Choose the color with even run index on the right of center.
        // Its positions have l(2(s-m)+1) modulo 2d in [0,d].
        for(int s=0;s<2*m;s++){
            int c=(l*(2*(s-m)+1)%(2*d)+2*d)%(2*d);
            if(c>d)continue;
            j[s]=c/2;
            if(c==0||c==d)partial.push_back(s);
            else full.push_back(s);
        }
        assert(partial.size()==size_t(2*h)&&full.size()+h==size_t(m));
        int first=partial[0],jr=j[first];
        for(int s=0;s<2*m;s++){
            int v=s-first-t*(j[s]-jr);
            i[s]=v/d;
        }
        for(int s:full)assert(d*i[s]+t*(j[s]-jr)==s-first);
        for(int a=0;a<2*h;a++)assert(j[partial[a]]==jr&&i[partial[a]]==a);
        if(r<128){
            U column=U(h&1)<<jr;
            for(int s:full)column^=U(1)<<j[s];
            if(!unit(column))return;
        }
        vertical+=n;
        std::vector<Projection> tests;
        if(h>=5){
            for(int a=0;a<=40;a++){
                int b=(a%2?(a+1)/2:-a/2);
                auto pos=[&](int s){return i[s]+b*(j[s]-jr);};
                int start=0,end=2*h-1;
                for(int s:full){start=std::min(start,pos(s));end=std::max(end,pos(s));}
                if(end-start>=128)continue;
                U base=0;
                for(int s:full)base^=U(1)<<(pos(s)-start);
                tests.push_back({base,-start});
            }
        }
        for(W choice=1;choice<=n;choice++){
            // A one rounds the corresponding tie down. The high half
            // corresponds to the sites to the right of the center.
            W upper=l%2?(choice^n):choice;
            W D=(upper<<h)|(rev(upper^n)>>(64-h));
            bool ok=true;
            for(auto test:tests)if(!unit(test.fixed^(U(D)<<test.shift))){ok=false;break;}
            if(!ok)continue;
            projected++;
            std::vector<int> s=full;
            for(int a=0;a<2*h;a++)if((D>>a)&1)s.push_back(partial[a]);
            std::sort(s.begin(),s.end());
            if(incidence(m,s)){
                hits++;
                std::cout<<"hit "<<m<<" "<<d<<" "<<l<<" "<<choice<<std::endl;
            }
        }
    }
};
}
int main(int argc,char**argv){
    assert(argc>=3);
    int mode=std::stoi(argv[1]);
    for(int i=2;i<argc;i++){
        int m=std::stoi(argv[i]);
        assert(m%2==1&&m>=5&&m<=LIMIT);
        Counts c;
        if(mode){
            for(int d=9;d<2*m-1;d+=2)if(m%d)
                for(int l=2;l<=d/2;l++)if(std::gcd(l,d)==1)c.test(m,d,l);
        }else{
            assert(m<=47);
            for(int d=3;d<2*m;d+=2)
                for(int l=1;l<=d/2;l++)
                    if(std::gcd(l,d)==1&&(d!=2*m-1||l!=m-1))c.test(m,d,l);
        }
        std::cout<<"classes "<<m<<" "<<mode<<" "<<c.raw<<" "<<c.vertical
                 <<" "<<c.projected<<" "<<c.hits<<std::endl;
    }
    return 0;
}
