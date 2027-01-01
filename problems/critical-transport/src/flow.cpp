// Directed finite evaluation of a two-type probability recursion.
// Probabilities are enclosed on a 2^-57 grid. No floating point operations.
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using Z=__int128_t;
using I=int64_t;
constexpr I D=I(1)<<57;
struct Rule {
    int arity,amp,delta,n,r,s;
    I cell(I a,I b,int sign,int side)const{
        // Mix two conditional child probabilities. The sign of the coefficient
        // is set by the parent. Round only approximate intermediate values.
        I y=I((Z(s+r)*a+Z(s-r)*b)/(2*s));
        I y2=I((Z(y)*y)>>57);
        I y3=I((Z(y2)*y)>>57);
        I y6=arity==6?I((Z(y3)*y3)>>57):0;
        Z t=Z(200)*(n+delta)*y+Z(n)*(Z(sign*amp)*y2-Z(40)*y3-Z(5)*y6);
        I x=I(t/(Z(200)*n));
        return clamp(x+4*side,I(0),D);
    }
};
int main(){
    int steps;
    Rule f;
    while(cin>>steps>>f.arity>>f.amp>>f.delta>>f.n>>f.r>>f.s){
        if(steps<1||steps>(1<<21)||!(f.arity==3||f.arity==6)||f.n<1||f.n>(1<<21)
          ||abs(f.delta)>f.n/100||f.r<=0||f.r>=f.s||f.s>100000||f.amp<0||f.amp>22)return 2;
        I l=D,r=D,L=D,R=D;
        for(int i=0;i<steps;i++){
            I u=f.cell(l,r,1,-1),v=f.cell(r,l,-1,-1);
            I U=f.cell(L,R,1,1),V=f.cell(R,L,-1,1);
            assert(u<=U&&v<=V);
            l=u;r=v;L=U;R=V;
        }
        cout<<D<<" "<<l<<" "<<L<<" "<<r<<" "<<R<<endl;
    }
    return cin.eof()?0:1;
}
