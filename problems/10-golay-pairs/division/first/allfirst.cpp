// Exhaustive original-equation search for every length <= q.
// Reduced a=W,b=lam^{-1} rev(W) imply a|X and b|Y over F_p.
// We generate all common cofactors h with X=ah,Y=bh, from the
// free sign choices X[0..k-1] of X where deg h=k-1. A non-sign
// Y entry at a chosen index cannot change at later recursion levels.
#include <iostream>
#include <string>
#include <cassert>
#include <algorithm>
#include <stdexcept>
#ifdef NDEBUG
#error This verifier requires assertions
#endif
#include <set>
#include <cstdint>
#include <map>
using namespace std;
int a[512],b[512],h[512],p,d,q;
uint64_t tested;
set<pair<string,string>> expected;
int coeff(int *row,int k,int pos) {
    int s=0;
    for(int i=max(0,pos-d);i<min(k,pos+1);++i)
        s+=row[pos-i]*h[i];
    return s%p;
}
bool valid(int v) {return v==1||v==p-1;}
void gen(int k){
    if(k>0 && h[k-1]){
        ++tested;
        bool viable=true;
        for(int i=k;i<d+k;++i){
            if(!valid(coeff(a,k,i)) || !valid(coeff(b,k,i))){
                viable=false; break;
            }
        }
        if(viable){
            string x,y;
            for(int i=0;i<d+k;++i){
                x+=coeff(a,k,i)==1?'+':'-';
                y+=coeff(b,k,i)==1?'+':'-';
            }
            assert(d+k==q);
            assert(expected.erase({x,y})==1);
        }
    }
    if(k==q-d) return;
    int known=coeff(a,k,k);
    for(int sign:{1,p-1}){
        h[k]=(sign+p-known)%p;
        if(valid(coeff(b,k+1,k))) gen(k+1);
    }
}
int main(int argc,char** argv){
    if(argc!=2 || (string(argv[1])!="4" && string(argv[1])!="16"))
        throw invalid_argument("expected number of words per class (4 or 16)");
    const int multiplicity=stoi(argv[1]);
    set<pair<int,string>> seen;
    int lam;
    map<pair<int,int>,int> count;
    map<pair<int,int>,uint64_t> cofactors;
    while(cin>>p){
        if(!(cin>>q>>d>>lam) || (p!=5 && p!=13) || lam<=0 || lam>=p)
            throw runtime_error("invalid filter header");
        string label(1, char(lam));
        assert(1<d && d<q && q<512 && (lam*lam+1)%p==0);
        for(int i=0;i<=d;++i){
            if(!(cin>>a[i]) || a[i]<0 || a[i]>=p)throw runtime_error("invalid coefficient");
            label+=char(a[i]);
            b[d-i]=(p-lam)*a[i]%p;
        }
        assert(a[0]==1 && a[d] && seen.insert({p,label}).second);
        for(int j=0;j<multiplicity;++j){
            string x,y; if(!(cin>>x>>y))throw runtime_error("missing word");
            assert(int(x.size())==q && int(y.size())==q);
            expected.insert({x,y});
        }
        assert(int(expected.size())==multiplicity);
        tested=0;
        gen(0);
        assert(expected.empty());
        count[{p,q}]++;
        cofactors[{p,q}]+=tested;
    }
    if(!cin.eof())throw runtime_error("unexpected trailing data");
    map<pair<int,int>,int> target;
    for(int r:{5,13}) {
        int bases=r==5?32:16;
        if(multiplicity==16) target[{r,4*r}]=bases;
        else for(int j=0; j<4; ++j) target[{r,(2*r)<<j}]=bases<<j;
    }
    if(count!=target)throw runtime_error("incomplete filter list");
    for(auto e:count) cout<<"p="<<e.first.first<<" q="<<e.first.second<<" filters="<<e.second<<" cofactors="<<cofactors[e.first]<<" words="<<multiplicity*e.second<<" shorter=0\n";
}
