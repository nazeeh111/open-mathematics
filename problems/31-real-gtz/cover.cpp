// Exact closed-box cover for the real (6,3) submatrix problem.
// C++17.  Endpoints of minor intervals are in units of 1/N,
// and endpoints of squared-minor intervals are in units of 1/N^2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
using Z = std::int64_t;
constexpr Z N = 1000000, L = 3*N/5, S = N/400;
struct Range { Z lo, hi; };
using Box = std::array<Range, 20>;
using Mask = unsigned;
std::array<std::array<int, 9>, 20> near{};
std::array<int, 1u<<20> type{};
std::array<Z, 4> counts{};
Z nodes = 0;
int deepest = 0;

int flip(int i) { return (i+10)%20; }
int at(int i, int j) { return 1+3*i+j; }

void prepare() {
    // Indices 0, 1..9, 10, 11..19 represent 1, X, det X, cof X.
    // Complementation is flip.  Two distinct entry labels are at
    // distance one just when they share a row or a column.
    for (int i=0; i<10; ++i) {
        int k=0;
        for (int j=0; j<10; ++j) if (i!=j) {
            bool far = i && j && (i-1)/3!=(j-1)/3 && (i-1)%3!=(j-1)%3;
            near[i][k] = far ? flip(j) : j;
            near[flip(i)][k++] = far ? j : flip(j);
        }
    }
    type[(1u<<10)-1]=1;
    for (int i=0; i<3; ++i) for (int j=0; j<3; ++j) {
        Mask row=1, col=1, corner=1;
        for (int a=0; a<3; ++a) for (int b=0; b<3; ++b) {
            Mask bit=1u<<at(a,b);
            if (a==i || b!=j) row |= bit;
            if (b==j || a!=i) col |= bit;
            if (a!=i || b!=j) corner |= bit;
            if (a!=i && b!=j) {
                Mask cof=1u<<flip(at(a,b));
                row |= cof;
                col |= cof;
                corner |= cof;
            }
        }
        type[row]=type[col]=2;
        type[corner]=3;
    }
}
Z floorN(Z x) { return x>=0 ? x/N : -((-x+N-1)/N); }
Z root(Z x) { // floor(sqrt(x)), 0 <= x <= N^2
    Z l=0, h=N+1;
    while (h-l>1) {
        Z m=(l+h)/2;
        if (m*m<=x) l=m;
        else h=m;
    }
    return l;
}
Range prod(Range a,Range b) { // raw scale N^2
    auto mm=std::minmax({a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi});
    return {mm.first,mm.second};
}
Range square(Range a) {
    Z l=std::max({Z(0),a.lo,-a.hi}), h=std::max(a.hi,-a.lo);
    return {l*l,h*h};
}
bool meet(Range &a,Z l,Z h) {
    a.lo=std::max(a.lo,l);
    a.hi=std::min(a.hi,h);
    return a.lo<=a.hi;
}
bool ordered(Range &a,Range &b) { // a >= b
    a.lo=std::max(a.lo,b.lo);
    b.hi=std::min(a.hi,b.hi);
    return a.lo<=a.hi && b.lo<=b.hi;
}
bool algebra(Box &p) {
    if (!ordered(p[2],p[3]) || !ordered(p[4],p[7]) ||
        !ordered(p[2],p[4]) || !ordered(p[1],p[2])) return false;
    for (int k : {5,6,8,9}) {
        if (!meet(p[1],std::max(p[k].lo,-p[k].hi),N) ||
            !meet(p[k],-p[1].hi,p[1].hi)) return false;
    }
    for (int i=0; i<3; ++i) for (int j=0; j<3; ++j) {
        int a=(i+1)%3, b=(i+2)%3, c=(j+1)%3, d=(j+2)%3;
        Range u=prod(p[at(a,c)],p[at(b,d)]), v=prod(p[at(a,d)],p[at(b,c)]);
        if (!meet(p[flip(at(i,j))], floorN(u.lo-v.hi), -floorN(v.lo-u.hi)))
            return false;
    }
    for (int i=0; i<3; ++i) {
        Z l=0,h=0;
        for (int j=0; j<3; ++j) {
            int k=at(i,j);
            Range v=prod(p[k],p[flip(k)]);
            l+=v.lo;
            h+=v.hi;
        }
        if (!meet(p[10],floorN(l),-floorN(-h))) return false;
    }
    return true;
}
bool lift(Range &p,Range q) {
    Range old=square(p);
    if (q.hi<old.hi) {
        Z h=q.hi==0 ? 0 : root(q.hi-1)+1;
        if (!meet(p,-h,h)) return false;
    }
    if (q.lo>old.lo) {
        // Keep the hull of the negative and positive intervals.
        // Round the inner endpoints towards zero.
        Z l=root(q.lo);
        if (p.lo>-l) p.lo=std::max(p.lo,l);
        if (p.hi<l) p.hi=std::min(p.hi,-l);
    }
    return p.lo<=p.hi;
}
bool contract(Box &p) {
    for (int pass=0; pass<5; ++pass) {
        if (!algebra(p)) return false;
        Box q;
        for (int i=0; i<20; ++i) q[i]=square(p[i]);
        for (int i=0; i<20; ++i) {
            int c=flip(i);
            Z a=0,b=0,bh=0;
            for (int j : near[i]) a+=q[j].hi;
            for (int j : near[c]) { b+=q[j].lo; bh+=q[j].hi; }
            // Either 125 q_i <= 25 A - 5 B + q_c, or both
            // 10 q_i <= A and 25 q_i <= B.
            Z u=25*a-5*b+q[c].hi;
            Z v=std::min(5*a,2*bh); // denominator 50
            if (50*q[i].lo>v) {
                Z slack=u-125*q[i].lo;
                if (slack<0) return false;
                for (int j : near[i])
                    q[j].lo=std::max(q[j].lo,q[j].hi-(slack+24)/25);
                for (int j : near[c])
                    q[j].hi=std::min(q[j].hi,q[j].lo+(slack+4)/5);
            }
            q[i].hi=std::min(q[i].hi,std::max((std::max(Z(0),u)+124)/125,(v+49)/50));
        }
        Box old=p;
        for (int i=1; i<20; ++i) if (!lift(p[i],q[i])) return false;
        bool changed=false;
        for (int i=1; i<20; ++i)
            if (p[i].lo!=old[i].lo || p[i].hi!=old[i].hi) changed=true;
        if (!changed) break;
    }
    return true;
}
int local(const Box &p) {
    Mask mask=0;
    for (int i=0; i<20; ++i) {
        if (p[i].lo>L || p[i].hi<-L) mask |= 1u<<i;
        else if (p[i].lo < -S || p[i].hi>S) return 0;
    }
    return type[mask];
}
void visit(Box p,int depth) {
    if (++nodes>10000000) {
        std::cerr<<"Node limit exceeded\n";
        std::exit(1);
    }
    deepest=std::max(depth,deepest);
    if (!contract(p)) { ++counts[0]; return; }
    if (int t=local(p)) { ++counts[t]; return; }
    int k=0;
    Z size=0;
    for (int i=1; i<=9; ++i) {
        Range q=square(p[i]);
        Z s=8*(q.hi-q.lo)+5*N*(p[i].hi-p[i].lo);
        if (s>size) { size=s; k=i; }
    }
    Range a=p[k];
    if (a.hi-a.lo<2 || depth>=120) {
        std::cerr<<"Unresolved box at depth "<<depth<<"\n";
        for (auto z:p) std::cerr<<z.lo<<" "<<z.hi<<"\n";
        std::exit(1);
    }
    Z m=(a.lo+a.hi)/2;
    if (a.lo<-N/10 && a.hi>N/10 && std::abs(m)<N/5) m=0;
    p[k].hi=m;
    visit(p,depth+1);
    p[k]={m,a.hi};
    visit(p,depth+1);
}
}
int main() {
    prepare();
    Box p;
    p.fill({-N,N});
    p[0]={N,N};
    p[1].lo=74*N/100;
    for (int i : {2,3,4,7}) p[i].lo=0;
    visit(p,0);
    if (nodes!=2*(counts[0]+counts[1]+counts[2]+counts[3])-1) return 1;
    std::cout<<"nodes "<<nodes<<"  depth "<<deepest<<"\n";
    std::cout<<"excluded "<<counts[0]<<"  A "<<counts[1]<<"  B "<<counts[2]
             <<"  C "<<counts[3]<<"\n";
}
