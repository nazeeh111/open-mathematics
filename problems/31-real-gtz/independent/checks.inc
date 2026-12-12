// Auxiliary tests. Compile after replacing main() in replay.cpp, for example:
// (sed '/^int main()/,$d' replay.cpp && cat checks.inc) | c++ -std=c++17 -O2 -x c++ - -o checks
#include <cassert>

using Vector=std::array<I,20>;
constexpr I D=576; // common denominator for three equality examples

Box enclosure(const Vector &num) {
    Box q;
    for (int h=0;h<20;++h) q[h]={num[h]*S/D,(num[h]*S+D-1)/D};
    return q;
}
void contains(const Box &q,const Vector &num) {
    for (int h=0;h<20;++h) {
        assert(q[h].lo*D<=num[h]*S);
        assert(q[h].hi*D>=num[h]*S);
    }
}

std::uint32_t draw();

void examples() {
    // A: all entries sqrt(5/9). B: rows (1,1,1),(0,s,s),(0,s,s).
    // C: rows (r,r,s),(r,r,s),(s,s,0), r=sqrt(45/64), s=sqrt(5/8).
    Vector cases[]={
        {D,320,320,320,320,320,320,320,320,320},
        {D,D,D,D,0,360,360,0,360,360,0,0,0,0,0,360,360,0,360,360},
        {D,405,405,360,405,405,360,360,360,0,0,225,225,0,225,225}
    };
    Signs signs;
    signs.fill(1);
    for (const Vector &v:cases) {
        for (int h=0;h<20;++h) {
            I A=0,B=0;
            for (int k:a[h]) A+=v[k];
            for (int k:b[h]) B+=v[k];
            if (v[h]) assert(125*v[h]==25*A-5*B+v[opposite(h)]);
            else assert(10*v[h]<=A && 25*v[h]<=B);
        }
        Box q=enclosure(v);
        for (int step=0;step<10;++step) {
            assert(order(q));
            assert(minors(q,signs));
            assert(constraints(q));
            contains(q,v);
        }
        assert(region(q));
        // Arbitrary boxes straddling each exact feasible input must
        // retain that point through every propagation step.
        for (int trial=0;trial<4096;++trial) {
            Box random=enclosure(v);
            for (auto &e:random) {
                e.lo-=draw()%(e.lo+1);
                e.hi+=draw()%(S-e.hi+1);
            }
            for (int step=0;step<5;++step) {
                assert(order(random));
                assert(minors(random,signs));
                assert(constraints(random));
                contains(random,v);
            }
        }
        std::array<int,3> rows{0,1,2},cols{0,1,2};
        do {
            do {
                for (int tr=0;tr<2;++tr) {
                    Vector w=v;
                    for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
                        int h=entry(i,j);
                        int t=tr ? entry(cols[j],rows[i]) : entry(rows[i],cols[j]);
                        w[t]=v[h];
                        w[t+10]=v[h+10];
                    }
                    auto box=enclosure(w);
                    assert(region(box));
                    for (int k=0;k<20;++k) {
                        Bound save=box[k];
                        if (w[k]) {
                            box[k]={9*S/25,9*S/25+1};
                            assert(!region(box));
                            ++box[k].lo;
                            assert(region(box));
                        } else {
                            box[k]={0,S/160000};
                            assert(region(box));
                            ++box[k].hi;
                            assert(!region(box));
                        }
                        box[k]=save;
                    }
                }
            } while (std::next_permutation(cols.begin(),cols.end()));
        } while (std::next_permutation(rows.begin(),rows.end()));
    }
    Box q=enclosure(cases[0]);
    q[9]={0,0};
    assert(!region(q));
    q=enclosure(cases[0]);
    q[11]={S,S};
    assert(!region(q));
}

std::uint32_t state=1;
std::uint32_t draw() {
    state=1664525u*state+1013904223u;
    return state;
}

void roots() {
    for (I r=0;r<=S;r+=16384) {
        for (I n:{r*r-1,r*r,r*r+1}) {
            if (n<0 || n>S*S) continue;
            I y=root(n),z=rootUp(n);
            assert(y*y<=n && (y+1)*(y+1)>n);
            assert(z*z>=n && (!z || (z-1)*(z-1)<n));
        }
    }
}

void rational_matrices() {
    // Check exact dyadic inputs against direct 2-by-2 deletion and
    // the six signed determinant monomials, independently of expansion.
    for (int n=0;n<100000;++n) {
        constexpr I scale=32;
        I x[3][3];
        Signs signs;
        Box q;
        q.fill({0,S});
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
            I t=static_cast<I>(draw()%33)-16;
            x[i][j]=t;
            int h=entry(i,j);
            signs[h]=t<0 ? -1 : 1;
            q[h].lo=q[h].hi=t*t*(S/(scale*scale));
        }
        assert(minors(q,signs));
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
            I m[4]; int t=0;
            for (int k=0;k<3;++k) if (k!=i)
                for (int l=0;l<3;++l) if (l!=j) m[t++]=x[k][l];
            I y=m[0]*m[3]-m[1]*m[2];
            I val=y*y*(S/(scale*scale*scale*scale));
            Bound v=q[11+3*i+j];
            assert(v.lo==val && v.hi==val);
        }
        I d=x[0][0]*x[1][1]*x[2][2]+x[0][1]*x[1][2]*x[2][0]+x[0][2]*x[1][0]*x[2][1]
            -x[0][2]*x[1][1]*x[2][0]-x[0][0]*x[1][2]*x[2][1]-x[0][1]*x[1][0]*x[2][2];
        assert(q[10].lo==d*d && q[10].hi==d*d);
    }
}

int main() {
    setup();
    roots();
    examples();
    rational_matrices();
    std::cout << "PASS roots, 3 boundary examples, 216 permutations, threshold tests, 12288 enclosing boxes and 100000 signed matrices\n";
}
