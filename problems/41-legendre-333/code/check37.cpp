// Independent validation of every emitted H3-invariant 37-pair.
// Check all lags, projective duplicates and orbit sizes using the literal
// group of 48 transformations. Count allowed words by coefficient extraction
// and necklaces by Burnside. Read one full energy split at a time on stdin.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Key=pair<U,U>;
using Poly=array<array<int64_t,205>,217>;
void need(bool ok){if(!ok){cerr<<"invalid 37 catalogue\n";exit(2);}}
static Poly coefs[13];

static int64_t fixed_words(int n,int shift) {
    int d=gcd(shift,12),k=12/d;
    int64_t total=0;
    for(int i=-9;i<=9;i+=2)
        if(n>=i*i && (1-i)%(3*k)==0 && (n-i*i)%(3*k)==0)
            total+=coefs[d][108+(1-i)/(3*k)][(n-i*i)/(3*k)];
    return total;
}
static int64_t burnside(int n){
    int64_t total=0;
    for(int t=0;t<12;++t)total+=fixed_words(n,t);
    need(total%12==0);
    return total/12;
}
struct Record {
    int v[74];
    U codes[12];
    void read(int n){
        int x;
        cin>>v[0];
        U code=0;
        for(int j=1,t=0;t<12;++t,j=2*j%37){
            cin>>x;
            need(bool(cin) && abs(x)<=9 && x%2);
            code=(code<<4)+((x+9)/2);
            v[j]=v[10*j%37]=v[26*j%37]=x;
        }
        need(abs(v[0])<=9 && v[0]%2);
        need(accumulate(v,v+37,0)==1 && inner_product(v,v+37,v,0)==n);
        copy(v,v+37,v+37);
        for(U& z:codes){
            z=code;
            code=(code>>4)+((code&15)<<44);
        }
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 1;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int t=atoi(argv[1]);
    need(0<=t && t<=12);
    int n=37+24*t;
    coefs[0][108][0]=1;
    for(int k=0;k<12;++k)
        for(int s=-9*k;s<=9*k;++s)for(int j=0;j<=204;++j)
            if(auto count=coefs[k][s+108][j])
                for(int x=-9;x<=9;x+=2)if(j+x*x<=204)
                    coefs[k+1][s+108+x][j+x*x]+=count;
    vector<Key> seen;
    int64_t mass=0;
    for(;;){
        cin>>ws;if(cin.eof())break;
        Record a,b;
        a.read(n);
        char sep;cin>>sep;need(sep=='|');
        b.read(650-n);
        for(int s=1;s<=18;++s)
            need(inner_product(a.v,a.v+37,a.v+s,0)+
                 inner_product(b.v,b.v+37,b.v+s,0)==-18);
        // A code omits the center, which is forced by the row sum.
        Key start={a.codes[0],b.codes[0]},best=start;
        int stab=0;
        for(int i=0;i<12;++i)for(int j:{i,(i+6)%12}){
            Key v={a.codes[i],b.codes[j]};
            stab+=v==start;best=min(best,v);
            swap(v.first,v.second);
            stab+=v==start;best=min(best,v);
        }
        need(stab>0 && 48%stab==0);
        mass+=48/stab;
        seen.push_back(best);
    }
    sort(seen.begin(),seen.end());
    need(!seen.empty() && adjacent_find(seen.begin(),seen.end())==seen.end());
    cout<<"split "<<t<<" energy "<<n<<" "<<650-n<<" words "<<fixed_words(n,0)
        <<" "<<fixed_words(650-n,0)<<" necklaces "<<burnside(n)<<" "<<burnside(650-n)
        <<" pairs "<<seen.size()<<" ordered "<<mass<<"\n";
}
