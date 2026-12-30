// Distribution of ternary combinations of the independent rows.
// The first n coordinates refer to opposite pairs of orbits in the skew word.
#include <iostream>
#include <cstdint>
#include <cassert>
using namespace std;
using U=uint64_t;
int n,m,r;
U A[22],B[22],full,cut,hit[50][50];
void run(int i,U a,U b){
    if(i==r){
        U y=a|b;
        hit[__builtin_popcountll(y&cut)][__builtin_popcountll(y&~cut)]++;
        return;
    }
    run(i+1,a,b);
    U u=A[i],v=B[i],x=full^a^b,w=full^u^v;
    run(i+1,(u&x)|(a&w)|(b&v),(v&x)|(b&w)|(a&u));
    run(i+1,(v&x)|(a&w)|(b&u),(u&x)|(b&w)|(a&v));
}
int main(){
    cin>>n>>m>>r;assert(0<n&&n<m&&m<=48&&0<r&&r<=22);
    full=(U(1)<<m)-1;cut=(U(1)<<n)-1;
    for(int i=0;i<r;i++)for(int j=0;j<m;j++){
        int v;cin>>v;assert(cin&&v>=0&&v<3);
        if(v==1)A[i]|=U(1)<<j;
        if(v==2)B[i]|=U(1)<<j;
    }
    run(0,0,0);
    for(int i=0;i<=n;i++)for(int j=0;j<=m-n;j++)if(hit[i][j])cout<<i<<" "<<j<<" "<<hit[i][j]<<"\n";
}
