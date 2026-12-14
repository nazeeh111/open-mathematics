#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <cmath>

namespace fixed {
using I=std::int64_t;
using W=__int128;
constexpr int bits=46;
constexpr I S=I(1)<<bits;
inline void need(bool ok,const char* what){
    if(!ok)throw std::runtime_error(what);
}
inline I ceilq(W a,I b){
    need(a>=0&&b>0,"ceil");
    W c=(a+b-1)/b;
    need(c<=W(1)<<62,"ceil range");
    return I(c);
}
inline I up(I x,I y){
    need(x>=0&&y>=0,"up");
    W v=(W(x)*y+S-1)>>bits;
    need(v<=W(1)<<62,"up range");
    return I(v);
}
inline I dn(I x,I y){
    need(x>=0&&y>=0,"dn");
    W v=W(x)*y>>bits;
    need(v<=W(1)<<62,"dn range");
    return I(v);
}
inline I low(I x,I y){
    need(x>=0&&y>0,"low");
    W v=W(x)*S/y;
    need(v<=W(1)<<62,"low range");
    return I(v);
}
inline I high(I x,I y){return ceilq(W(x)*S,y);}
inline I lo(I x,I y){return low(x,y);}
inline I hi(I x,I y){return high(x,y);}
inline I squareDn(I x){return dn(x,x);}
inline I squareUp(I x){return up(x,x);}
inline I cubeUp(I x){return up(x,squareUp(x));}
inline I cubeDn(I x){return dn(x,squareDn(x));}
inline I sqrtDown(I x){
    need(x>=0,"sqrt");
    I r=I(std::sqrt(double(x)*S));
    W w=W(x)*S;
    while(W(r)*r>w)--r;
    while(W(r+1)*(r+1)<=w)++r;
    return r;
}
inline I sqrtUp(I x){return sqrtDown(x)+1;}
inline I expBelow(I x){
    // Lower bound for exp(-x).
    need(0<=x&&x<=1000*S,"exponent");
    I y=S-ceilq(x,1<<22);
    for(int j=0;j<22;j++)y=squareDn(y);
    return y;
}
inline I expAbove(I x){
    // Upper bound for exp(-x), also valid for negative x.
    need(-10*S<=x&&x<=1000*S,"exponent");
    I y=hi(S,S+(x>=0?x/(1<<22):-ceilq(-W(x),1<<22)));
    for(int j=0;j<22;j++)y=squareUp(y);
    return y;
}
inline double show(I x){return double(x)/S;}
} // namespace fixed
