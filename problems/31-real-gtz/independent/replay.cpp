// Independent integer-interval replay of the 3 by 3 real-box implication.
// c++ -O3 -std=c++17 replay.cpp -o replay && ./replay
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
using I = std::int64_t;
using Count = std::uint64_t;
constexpr I S = I{1} << 30;
struct Bound { I lo, hi; };                     // closed [lo/S,hi/S]
using Box = std::array<Bound,20>;               // q, indexed as in the contract
using Signs = std::array<int,10>;
constexpr int entry(int i,int j) { return 1+3*i+j; }
constexpr int opposite(int h) { return h<10 ? h+10 : h-10; }
std::array<std::array<int,9>,20> a,b;
std::array<unsigned,28> regions;
Count nodes=0, excluded=0, covered=0;
int deepest=0;

[[noreturn]] void fail(const char *message) {
    std::cerr << "INCOMPLETE: " << message << '\n';
    std::exit(1);
}
int bits(unsigned x) {
    int n=0;
    while (x) { ++n; x &= x-1; }
    return n;
}
void setup() {
    // Six ground elements are numbered 0,...,5.
    unsigned label[20] = {7};
    for (int i=0;i<3;++i)
        for (int j=0;j<3;++j)
            label[entry(i,j)] = (7u ^ (1u<<j)) | (1u<<(3+i));
    for (int h=0;h<10;++h) label[h+10]=63u ^ label[h];
    for (int h=0;h<20;++h) {
        int na=0,nb=0;
        for (int k=0;k<20;++k) {
            int d=3-bits(label[h]&label[k]);
            if (d==1 && na<9) a[h][na++]=k;
            else if (d==2 && nb<9) b[h][nb++]=k;
            else if (!((d==0 && k==h) || (d==3 && k==opposite(h))))
                fail("triple indexing");
        }
        if (na!=9 || nb!=9) fail("neighborhood sizes");
    }
    // A is fixed. For B choose the exceptional column and its sole
    // large entry (or transpose). For C choose the sole small entry.
    int n=0;
    regions[n++]=(1u<<10)-1;
    for (int r=0;r<3;++r) for (int c=0;c<3;++c) {
        unsigned col=1,row=1,corner=1;
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
            int h=entry(i,j);
            if (j!=c || i==r) col |= 1u<<h;
            if (i!=r || j==c) row |= 1u<<h;
            if (i!=r || j!=c) corner |= 1u<<h;
            if (i!=r && j!=c) {
                unsigned bit=1u<<opposite(h);
                col |= bit; row |= bit; corner |= bit;
            }
        }
        regions[n++]=col;
        regions[n++]=row;
        regions[n++]=corner;
    }
}

bool intersect(Bound &x,Bound y) {
    x.lo=std::max(x.lo,y.lo);
    x.hi=std::min(x.hi,y.hi);
    return x.lo<=x.hi;
}
Bound neg(Bound x) { return {-x.hi,-x.lo}; }

// Integer floor of sqrt(n), 0 <= n <= S^2. Newton iteration starts
// from above and cannot skip past the floor, by AM-GM.
I root(I n) {
    if (n<=1) return n;
    I x=S;
    for (;;) {
        I y=(x+n/x)/2;
        if (y>=x) return x;
        x=y;
    }
}
I rootUp(I n) {
    I r=root(n);
    return r*r==n ? r : r+1;
}
Bound magnitude(Bound q) { return {root(q.lo*S),rootUp(q.hi*S)}; }
I down(I t) { return t>=0 ? t/S : -((-t+S-1)/S); }
Bound scaled(Bound t) { return {down(t.lo),-down(-t.hi)}; }
Bound product(Bound x,Bound y) {                 // denominator S^2
    I u=x.lo*y.lo,v=x.lo*y.hi,w=x.hi*y.lo,z=x.hi*y.hi;
    return {std::min({u,v,w,z}),std::max({u,v,w,z})};
}
Bound square(Bound x) {
    I l=x.lo*x.lo,h=x.hi*x.hi;
    return scaled({x.lo<=0 && x.hi>=0 ? 0 : std::min(l,h),std::max(l,h)});
}

bool order(Box &q) {
    // All entries have magnitude <= X_11. On the nonnegative
    // first row and column the specified order survives squaring.
    auto ge = [&](int u,int v) {
        q[u].lo=std::max(q[u].lo,q[v].lo);
        q[v].hi=std::min(q[v].hi,q[u].hi);
        return q[u].lo<=q[u].hi && q[v].lo<=q[v].hi;
    };
    for (int h=2;h<10;++h) if (!ge(1,h)) return false;
    return ge(4,7) && ge(2,4) && ge(2,3);
}

// Enclose the signed minors, using cyclic orders for cofactor signs.
// Products are bounded by S^2, raw cofactors by 2 S^2, and raw
// expansions of the determinant by 3 S^2 after clipping the cofactors.
bool minors(Box &q,const Signs &sign) {
    Box p{};
    for (int h=1;h<10;++h) {
        p[h]=magnitude(q[h]);
        if (sign[h]<0) p[h]=neg(p[h]);
    }
    for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
        int u=(i+1)%3,v=(i+2)%3,s=(j+1)%3,t=(j+2)%3;
        Bound x=product(p[entry(u,s)],p[entry(v,t)]);
        Bound y=product(p[entry(u,t)],p[entry(v,s)]);
        int h=opposite(entry(i,j));
        p[h]=scaled({x.lo-y.hi,x.hi-y.lo});
        if (!intersect(p[h],{-S,S}) || !intersect(q[h],square(p[h])))
            return false;
    }
    for (int r=0;r<3;++r) for (int transpose=0;transpose<2;++transpose) {
        Bound det{0,0};
        for (int k=0;k<3;++k) {
            int h=transpose ? entry(k,r) : entry(r,k);
            Bound term=product(p[h],p[opposite(h)]);
            det.lo+=term.lo;
            det.hi+=term.hi;
        }
        Bound d=scaled(det);
        if (!intersect(d,{-S,S}) || !intersect(q[10],square(d))) return false;
    }
    return true;
}

// For each inequality, its maximum slack on a product box gives
// each variable's room to move away from its favorable endpoint.
// Negative slack kills a branch. For a disjunction take the hull
// of the bounds allowed by all surviving branches.
bool constraints(Box &q) {
    for (int h=0;h<20;++h) {
        Bound &x=q[h],&c=q[opposite(h)];
        I au=0,bl=0,bu=0;
        for (int k:a[h]) au+=q[k].hi;
        for (int k:b[h]) { bl+=q[k].lo; bu+=q[k].hi; }
        I d=25*au-5*bl+c.hi-125*x.lo;
        I e=au-10*x.lo, f=bu-25*x.lo;
        bool left=d>=0,right=e>=0 && f>=0;
        if (!left && !right) return false;
        // Distances are rounded UP since q is real.
        I dx=left ? (d+124)/125 : 0;
        I da=left ? (d+24)/25 : 0;
        if (right) {
            dx=std::max(dx,std::min((e+9)/10,(f+24)/25));
            da=std::max(da,e);
        }
        x.hi=std::min(x.hi,x.lo+dx);
        if (da<S) for (int k:a[h]) q[k].lo=std::max(q[k].lo,q[k].hi-da);
        if (!right) {
            c.lo=std::max(c.lo,c.hi-d);
            if (d<5*S) for (int k:b[h]) q[k].hi=std::min(q[k].hi,q[k].lo+(d+4)/5);
        }
        if (!left && f<S) for (int k:b[h]) q[k].lo=std::max(q[k].lo,q[k].hi-f);
    }
    return true;
}

bool region(const Box &q) {
    unsigned large=0;
    for (int h=0;h<20;++h) {
        if (25*q[h].lo>9*S) large |= 1u<<h;
        else if (160000*q[h].hi>S) return false;
    }
    return std::find(regions.begin(),regions.end(),large)!=regions.end();
}

void visit(Box q,const Signs &sign,int depth) {
    ++nodes;
    deepest=std::max(deepest,depth);
    if ((nodes&((1u<<19)-1))==0)
        std::cerr << "nodes " << nodes << " covered " << covered << " depth " << deepest << '\n';
    if (!order(q) || !minors(q,sign)) { ++excluded; return; }
    for (int pass=0;pass<3;++pass) {
        if (!constraints(q) || !order(q)) { ++excluded; return; }
    }
    if (region(q)) { ++covered; return; }

    int k=1;
    auto width = [&](int h) { return q[h].hi-q[h].lo; };
    for (int h=2;h<10;++h) if (width(h)>width(k)) k=h;
    if (width(k)<=1 || depth>=270) {
        for (int h=0;h<20;++h)
            std::cerr << h << " " << q[h].lo << " " << q[h].hi << '\n';
        fail("unresolved box");
    }
    // Include the midpoint in both children: these are real intervals.
    I hi=q[k].hi,mid=(q[k].lo+hi)/2;
    q[k].hi=mid;
    visit(q,sign,depth+1);
    q[k]={mid,hi};
    visit(q,sign,depth+1);
}
} // namespace

int main() {
    setup();
    for (int mask=0;mask<16;++mask) {
        Signs sign;
        sign.fill(1);
        for (int k=0;k<4;++k)
            if ((mask>>k)&1) sign[entry(1+k/2,1+k%2)]=-1;
        Box q;
        q.fill({0,S});
        q[0]={S,S};
        q[1].lo=1369*S/2500; // outward lower bound for (37/50)^2
        visit(q,sign,0);
        std::cerr << "orthant " << mask << " complete at " << nodes << " nodes\n";
    }
    if (nodes!=2*(covered+excluded)-16) fail("tree count");
    std::cout << "PASS " << nodes << " nodes, " << excluded << " excluded, "
              << covered << " covered, depth " << deepest << '\n';
}
