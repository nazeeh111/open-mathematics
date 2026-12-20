// A forward probability calculation independent of the Bellman computations.
// Integer enclosing powers give a feasible beta multiplier at each state.
#include <algorithm>
#include <cstdint>
#include <utility>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using W = __int128;
constexpr I R = I(1) << 14;
constexpr I Q = I(1) << 54;
constexpr I L = I(1) << 28;

void check(bool valid) {
    if (!valid) throw std::runtime_error("failed lattice comparison");
}

struct Children {
    int left, right;
};

I multiply(I a, I b, bool up) {
    return I((W(a)*b + (up ? Q-1 : 0)) >> 54);
}

std::pair<I,I> powers(I v, bool up) {
    I x = v*(Q/L);
    I m = x;
    for (int j=0; j<4; j++) m=multiply(m,m,up);
    return {m,multiply(m,x,up)};
}

Children choose(int i) {
    if (200*i < 119*R) return {-1,-1};
    I a=0,b=L;
    auto good = [i](I v) {
        auto f = powers(v, true);
        W threshold = 81*W(17)*f.first + 119*(Q+W(16)*f.second);
        return R*threshold <= W(200)*i*Q;
    };
    while (a+1<b) {
        I c=(a+b)/2;
        if (good(c)) a=c;
        else b=c;
    }
    check(good(a));
    auto f=powers(a,false);
    int x=int(W(17)*R*f.first/Q), y=int(W(16)*R*f.second/Q);
    check(0<=y && y<=x && x<i);
    return {x,y};
}

int main() {
    const int end=16*R;
    std::vector<Children> grid(end+1);
    for (int i=0; i<=end; i++) grid[i]=choose(i);
    std::vector<I> law(end+1), next(end+1);
    law[end]=Q;
    for (int b=16; b>=1; --b) {
        std::fill(next.begin(), next.end(), 0);
        for (int i=end; i>=0; i--) {
            if (!law[i] || grid[i].left<0) continue;
            check(law[i]<=Q);
            law[grid[i].left]+=law[i]*81/200;
            next[grid[i].right]+=law[i]*119/200;
        }
        law.swap(next);
    }
    W y=0, mass=0;
    for (int i=1; i<=end; ++i) {
        mass+=law[i];
        y+=W(i)*law[i];
    }
    check(mass<=Q && W(100000000)*y > W(37058718)*Q*R);
    std::cout<<"Forward bound in billionths "<<I(1000000000*y/(W(Q)*R))<<"\n";
}
