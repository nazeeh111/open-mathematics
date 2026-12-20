// Noncentral margins divisible by three. Ordered support census, then signed tests.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr U mask=(1ULL<<37)-1;
constexpr int half=(1<<18)-1;
U rotate37(U x,int d){return ((x<<d)|(x>>(37-d)))&mask;}
U prod(U x,U y){
    U z=0;
    while(x){
        int i=__builtin_ctzll(x);
        z^=rotate37(y,i);
        x&=x-1;
    }
    return z;
}
U inv37(U x){
    U t=x;
    for(int i=0;i<16;i++)t=prod(prod(t,t),x);
    return prod(t,t);
}
int ix(int j){return min(j,37-j)-1;}
using Ints=array<int,37>;
static long long counts[9];
static map<int,long long> rows,signs,pass;
void check(int x,int y){
    int z=half-x-y;
    counts[2]++;
    if(__builtin_popcount(z)%2)return;
    counts[3]++;
    Ints col{},base{},rev{};
    for(int j=1;j<37;j++){
        int i=ix(j);
        col[j]=((x>>i)&1)?0:((y>>i)&1)?1:2;
        rev[j]=col[j]==2?1:-1;
        base[j]=j<=18?1:rev[j];
    }
    // Linear sign tests modulo eight, indices 0..17, bit 18 for right side.
    int piv[18]={},rank=0;
    for(int d=1;d<=18;d++){
        int B=0,r=0;
        for(int j=1;j<37;j++){
            int k=(d+37-j)%37;
            if(k<j||col[k]!=col[j])continue;
            int c=rev[j]*base[j]*base[k];
            if(j==k)B+=c;
            else{
                B+=2*c;
                r^=(1<<ix(j))^(1<<ix(k));
            }
        }
        assert((B+1)%4==0);
        if(((B+1)/4)%2)r|=1<<18;
        while(r&half){
            int p=__builtin_ctz(r);
            if(!piv[p]){piv[p]=r;rank++;r=0;break;}
            r^=piv[p];
        }
        if(r)return;
    }
    counts[4]++;
    rows[rank]++;
    int freebits=0;
    for(int k=0;k<18;k++)if(!piv[k])freebits|=1<<k;
    for(int choice=freebits;;choice=(choice-1)&freebits){
        int bits=choice|(1<<18);
        for(int k=17;k>=0;k--)if(piv[k]&&__builtin_parity(piv[k]&bits))bits|=1<<k;
        counts[5]++;signs[rank]++;
        Ints a{};int e=0;
        for(int j=1;j<37;j++){
            a[j]=base[j]*(((bits>>ix(j))&1)?-1:1);
            if(col[j]==2)e+=a[j];
        }
        if(!e){
            counts[6]++;
            bool ok=true;
            for(int d=1;d<=18&&ok;d++){
                int c=0;
                for(int j=1;j<37;j++){
                    int k=(j+d)%37;
                    if(col[j]==col[k])c+=a[j]*a[k];
                }
                if(c!=-1)ok=false;
            }
            if(ok){
                counts[7]++;pass[rank]++;
                string v,w;
                for(int j=1;j<37;j++){
                    v+=a[j]==1?'+':'-';
                    w+=a[j]*(col[j]? -1:1)==1?'+':'-';
                }
                cout<<v<<" "<<w<<"\n";
            }
        }
        if(!choice)break;
    }
}
int main(){
    for(int x=0;x<=half;x++){
        counts[0]++;
        if(x==half)continue;
        U u=1;
        for(int i=1;i<=18;i++)if(x>>(i-1)&1)u|=(1ULL<<i)|(1ULL<<(37-i));
        U t=inv37(u);
        assert(prod(u,t)==1&&(t&1));
        counts[1]++;
        int y=(t>>1)&half;
        if(x&y)continue;
        check(x,y);
    }
    for(auto [k,n]:rows)cerr<<k<<" "<<n<<" "<<signs[k]<<" "<<pass[k]<<"\n";
    cerr<<"total";
    for(int i=0;i<8;i++)cerr<<" "<<counts[i];
    cerr<<"\n";
}
