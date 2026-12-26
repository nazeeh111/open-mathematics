#pragma once
// GF(2^36) in the even ideal of F2[C37], its fixed field, and coordinates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using V=uint32_t;
constexpr int K=1<<18, L=K-1;
constexpr U full=(U(1)<<37)-1;
constexpr int unit=L; // all off-zero positions
#define ensure(t) do{if(!(t)){cerr<<"failure at line "<<__LINE__<<endl;exit(2);}}while(0)
static inline int wt(U x){return __builtin_popcountll(x);}
static U normrep(U x){return wt(x)&1?x^full:x;}
static U rot(U x,int n){return ((x<<n)|(x>>(37-n)))&full;}
static U dec(U x,int h){
    U y=0;
    for(;x;x&=x-1)y|=U(1)<<((h*__builtin_ctzll(x))%37);
    return y;
}
static U prod(U a,U b){
    U r=0;
    while(b){r^=rot(a,__builtin_ctzll(b));b&=b-1;}
    return r;
}
static int rval(U x){
    ensure(!(x&1)&&dec(x,36)==x&&x<=full);
    return int((x>>1)&L);
}
static U wide(int x){
    U m=U(x)<<1;
    return m|dec(m,36);
}
static int plain(int x,int y){return rval(prod(wide(x),wide(y)));}
static int slow(int x,int k){
    int r=unit;
    for(;k;k/=2){
        if(k%2)r=plain(r,x);
        x=plain(x,x);
    }
    return r;
}
static int log0[K],exp0[2*K],sq[K],inv[K],half[K];
static U theta;
static int kappa;
static inline int mul(int x,int y){
    return (!x||!y)?0:exp0[log0[x]+log0[y]];
}
struct Scale{
    U table[3][64];
    void init(U a){
        for(int i=0;i<3;i++){
            table[i][0]=0;
            for(int j=1;j<64;j++){
                int k=__builtin_ctz(j)+1+6*i;
                table[i][j]=table[i][j&(j-1)]^rot(a,k)^rot(a,37-k);
            }
        }
    }
    U get(int t)const{return table[0][t&63]^table[1][(t>>6)&63]^table[2][t>>12];}
};
static void init(){
    // 2 has order 36 modulo 37. The real subfield has dimension 18,
    // in the basis z^i+z^-i.  z/(z+z^-1) has relative trace one.
    int g=0;
    for(int k=1;k<K;k++){
        bool good=true;
        for(int d:{3,7,19,73})if(slow(k,L/d)==unit)good=false;
        if(good){g=k;break;}
    }
    ensure(g>0);
    int x=unit;
    for(int i=0;i<L;i++){
        ensure(x&&exp0[log0[x]]!=x);
        log0[x]=i;
        exp0[i]=exp0[i+L]=x;
        x=plain(x,g);
    }
    ensure(x==unit);
    fill(half,half+K,-1);
    for(int k=0;k<K;k++){
        sq[mul(k,k)]=k; // inverse square map
        if(k)inv[k]=exp0[L-log0[k]];
        half[mul(k,k)^k]=k;
    }
    theta=rot(wide(inv[1]),1);
    kappa=mul(inv[1],inv[1]);
    ensure((theta^dec(theta,36))==wide(unit));
    ensure(prod(theta,dec(theta,36))==wide(kappa)&&half[kappa]<0);
    for(int k=0;k<K;k++)ensure(mul(sq[k],sq[k])==k&&(!k||mul(k,inv[k])==unit));
}
