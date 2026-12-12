// Exhaust the length-37 projections fixed by 10. One job for each energy split.
// The zero coordinate is determined by the other twelve orbit values.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using Key = uint64_t;
using Word = array<int8_t,13>;
using Sig = array<int,6>;
using Count = int64_t;
static unsigned choices[13][217][205];
static int idx[37];
static Word x;
static Count necklaces[2], words[2];
static int energy, side;
static Sig signature(const Word& w) {
    int a[74];
    for(int i=0;i<37;++i) a[i]=a[i+37]=w[idx[i]];
    Sig c{};
    for(int j=0;j<6;++j)
        for(int i=0;i<37;++i) c[j]+=a[i]*a[i+(1<<j)];
    return c;
}
static Key key(const Sig& c,bool reverse) {
    // A word and its complement can have different least rotations.
    // Rotate AFTER complementing, never compare only sorted lists of lags.
    Key z=0;
    for(int a:c)z=(z<<10)+((reverse?-18-a:a)+1024)/4;
    Key best=z;
    for(int j=1;j<6;++j) {
        z=(z>>10)|((z&1023)<<50);
        best=min(best,z);
    }
    return best;
}
struct Item { Key code; Word word; int8_t period; };
static vector<Item> light;
static vector<int> first,following;
static unsigned bucket(Key k) {
    k^=k>>30; k*=0xbf58476d1ce4e5b9ULL;
    k^=k>>27; k*=0x94d049bb133111ebULL;
    return (k^(k>>31))&(first.size()-1);
}
static map<pair<int,int>,array<Count,2>> counts;
static Count total,raw;
static void show(const Word& w,int shift) {
    cout<<int(w[12]);
    for(int r=0;r<12;++r)cout<<' '<<int(w[(r+shift)%12]);
}
static void combine(const Word& b,int pb,const Sig& c,Key want) {
    for(int i=first[bucket(want)];i>=0;i=following[i]) {
        const Item& z=light[i];
        if(z.code!=want || (energy==325 && b<z.word))continue;
        auto a=signature(z.word);
        int d=gcd(gcd((int)z.period,pb),6);
        for(int k=0;k<d;++k) {
            if(b==z.word && k>d-k)continue;
            int j=0;
            while(j<6 && a[j]+c[(j+k)%6]==-18)++j;
            if(j<6) continue;
            Count mult=z.period*pb/d;
            if(z.word!=b || (2*k)%d) mult*=2;
            ++total; raw+=mult;
            auto& v=counts[minmax(int(z.word[12]),int(b[12]))];
            ++v[0]; v[1]+=mult;
            show(z.word,0);cout<<" | ";show(b,k);cout<<'\n';
        }
    }
}
static void emit(int p) {
    ++necklaces[side];words[side]+=p;
    auto c=signature(x);
    Key z=key(c,side!=0);
    if(side) combine(x,p,c,z);
    else light.push_back({z,x,static_cast<int8_t>(p)});
}
static void gen(int i,int p,int s,int n) {
    if(i==12) {
        if(12%p==0 && s==0 && n==0)emit(p);
        return;
    }
    int a=i?x[i-p]:-9;
    unsigned mask=choices[12-i][108+s][n] & (~0u<<((a+9)/2));
    while(mask) {
        int v=2*__builtin_ctz(mask)-9;
        mask&=mask-1;
        x[i]=static_cast<int8_t>(v);
        gen(i+1,v==a?p:i+1,s-v,n-v*v);
    }
}
static void generate(int n) {
    for(int b:{-5,1,7}) {
        x[12]=static_cast<int8_t>(b);
        if(n>=b*b)gen(0,1,(1-b)/3,(n-b*b)/3);
    }
}
int main(int argc,char** argv) {
    if(argc!=2)return 1;
    int t=atoi(argv[1]);
    if(t<0||t>12)return 1;
    energy=37+24*t;
    idx[0]=12;
    for(int i=0,v=1;i<36;++i,v=2*v%37)idx[v]=i%12;
    choices[0][108][0]=1;
    for(int k=1;k<=12;++k)for(int s=9*(1-k);s<=9*(k-1);++s)
        for(int n=0;n<=204;++n) if(choices[k-1][108+s][n])
            for(int a=-9;a<=9;a+=2)if(n+a*a<=204)
                choices[k][108+s+a][n+a*a]|=1u<<((a+9)/2);
    generate(energy);
    size_t m=1;
    while(m<light.size()*2)m<<=1;
    first.assign(m,-1);
    for(size_t i=0;i<light.size();++i) {
        int& f=first[bucket(light[i].code)];
        following.push_back(f); f=(int)i;
    }
    side=1;
    if(energy==325) {
        for(const auto& r:light) {
            auto c=signature(r.word);
            combine(r.word,r.period,c,key(c,true));
        }
        necklaces[1]=necklaces[0];words[1]=words[0];
    } else generate(650-energy);
    cout.flush();
    if(!cout)return 2;
    cerr<<"split "<<t<<" energy "<<energy<<" "<<650-energy
        <<" words "<<words[0]<<" "<<words[1]<<" necklaces "<<necklaces[0]<<" "<<necklaces[1]
        <<" pairs "<<total<<" ordered "<<raw<<"\n";
    for(auto const& v:counts)cerr<<"centers "<<t<<" "<<v.first.first<<" "<<v.first.second
        <<" "<<v.second[0]<<" "<<v.second[1]<<"\n";
}
