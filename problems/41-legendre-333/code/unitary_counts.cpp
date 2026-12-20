#include <array>
#include <cstdint>
#include <map>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
using U=uint64_t;
constexpr int p=37,L=19684;
constexpr U mask=(1ULL<<p)-1;
using V=array<int,p>;
struct Pair {U X,Y;};
Pair A[L],B[L];
U hit[p+1];
V times(const V& x,const V& y){
    V c{};
    for(int i=0;i<p;i++)for(int j=0;j<p;j++)c[(i+j)%p]+=x[i]*y[j];
    for(int& k:c)k%=3;
    return c;
}
int main(){
    string g="1100002020021211202020221100011202200",o="0020022020000222022220222000020220020";
    V x,y;
    for(int i=0;i<p;i++){x[i]=o[i]-'0';y[i]=g[i]-'0';}
    V t=x;
    for(int i=0;i<L;i++){
        if(i)assert(t!=x);
        for(int j=0;j<p;j++){
            if(t[j]==1){A[i].X|=1ULL<<j;B[i].X|=1ULL<<(2*j%p);}
            if(t[j]==2){A[i].Y|=1ULL<<j;B[i].Y|=1ULL<<(2*j%p);}
        }
        t=times(t,y);
    }
    assert(t==x);
    for(int i=0;i<L;i++)for(int j=0;j<L;j++){
        U a=A[i].X,b=A[i].Y,c=B[j].X,d=B[j].Y;
        U zeros=(a&c)|(b&~(c|d))|(d&~(a|b));
        int r=37-__builtin_popcountll(zeros);
        assert(r%3==1);
        if(r<=10&&hit[r]<4){
            U ones=(mask&~(a|b|c|d))|(a&d)|(b&c);
            cout<<i<<" "<<j<<" "<<r<<" ";
            for(int k=0;k<37;k++)cout<<(zeros>>k&1?'0':ones>>k&1?'+':'-');
            cout<<"\n";
        }
        hit[r]++;
    }
    for(int i=1;i<=37;i+=3)cout<<i<<" "<<hit[i]<<" "<<hit[i]/37<<"\n";
}
