// Thirteen or fourteen directions in rank four, with multiplicities.
// C++17, GCC or Clang with __uint128_t. No input files.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using std::array;
using std::vector;
using List = vector<int>;
using Point = array<int,3>;
using Matrix = array<int,3>;   // three packed columns
using Four = array<int,4>;
using Mask = __uint128_t;

void require(bool ok) {
    if (!ok) throw std::logic_error("failed check in rank four");
}
constexpr int inv[] = {0,1,3,2,4};
Mask bit(int i) { return Mask(1)<<i; }
int first(Mask m) {
    require(m!=0);
    if (std::uint64_t(m)) return __builtin_ctzll(std::uint64_t(m));
    return 64+__builtin_ctzll(std::uint64_t(m>>64));
}
int size(Mask s) {
    return __builtin_popcountll(std::uint64_t(s))+
           __builtin_popcountll(std::uint64_t(s>>64));
}

// Elements of F_5^3 in base five, least significant coordinate first.
// The points at infinity are (v[h],0) for h in pg, the others (v[x],1).
Point v[125];
List pg;
int plusV[125][125], minusV[125][125], dot[125][125];
int scale[5][125], norm[125];
Mask join[125][125], level[125][5];

void geometry() {
    for (int a=0;a<125;++a) v[a]={a%5,a/5%5,a/25};
    for (int a=0;a<125;++a) {
        for (int j=0;j<5;++j) for (int k=2;k>=0;--k)
            scale[j][a]=5*scale[j][a]+j*v[a][k]%5;
        for (int x : v[a]) if (x) {
            norm[a]=scale[inv[x]][a];
            break;
        }
        if (a && a==norm[a]) pg.push_back(a);
        for (int b=0;b<125;++b) {
            for (int j=2;j>=0;--j) {
                plusV[a][b]=5*plusV[a][b]+(v[a][j]+v[b][j])%5;
                minusV[a][b]=5*minusV[a][b]+(v[a][j]+5-v[b][j])%5;
                dot[a][b]+=v[a][j]*v[b][j];
            }
            dot[a][b]%=5;
            level[a][dot[a][b]]|=bit(b);
        }
    }
    require(pg.size()==31);
    for (int a=0;a<125;++a) for (int b=0;b<125;++b)
        for (int j=0;j<5;++j) join[a][b]|=bit(plusV[a][scale[j][minusV[b][a]]]);
}
int transformPoint(const Matrix& M,int a) {
    int b=0;
    for (int j=0;j<3;++j) b=plusV[b][scale[v[a][j]][M[j]]];
    return b;
}

// Choose all possible images of the standard frame. Mark equivalent
// lists by inverse image. Retain the projective stabilizer, up to scale.
struct Horizon {
    List points;
    vector<Matrix> stabilizer;
};
vector<Horizon> horizons(int b,bool doubled,int lineCap) {
    const List frame={1,5,25,31};
    vector<Horizon> out;
    std::set<List> seen;
    auto take=[&](List H) {
        std::sort(H.begin(),H.end());
        if (seen.count(H)) return;
        for (int h : pg) {
            int count=0;
            for (int u : H) count+=!dot[u][h];
            if (count>lineCap) return;
        }
        List F=H;
        F.erase(std::unique(F.begin(),F.end()),F.end());
        vector<Matrix> group;
        for (int a : F) for (int b1 : F) for (int c : F) {
            if (a==b1 || a==c || b1==c) continue;
            auto zero=[&](int h){ return !dot[h][a]&&!dot[h][b1]&&!dot[h][c]; };
            if (std::any_of(pg.begin(),pg.end(),zero)) continue;
            for (int j=1;j<=4;++j) for (int k=1;k<=4;++k) {
                Matrix M={a,scale[j][b1],scale[k][c]};
                int last=norm[transformPoint(M,31)];
                if (!std::binary_search(F.begin(),F.end(),last)) continue;
                int inverse[125]={};
                for (int p : pg) inverse[norm[transformPoint(M,p)]]=p;
                List L;
                for (int p : H) {
                    require(inverse[p]!=0);
                    L.push_back(inverse[p]);
                }
                std::sort(L.begin(),L.end());
                seen.insert(L);
                if (L==H) group.push_back(M);
            }
        }
        require(!group.empty());
        out.push_back({H,group});
    };
    int k=b-4-int(doubled);
    require(0<=k && k<=2);
    if (k==0) take(frame);
    for (int p : pg) if (!std::binary_search(frame.begin(),frame.end(),p)) {
        List h=frame;
        h.push_back(p);
        if (k==1 && !doubled) take(h);
        if (k==1 && doubled) for (int q : h) {
            List s=h;
            s.push_back(q);
            take(s);
        }
        if (k==2) for (int q : pg)
            if (q>p && !std::binary_search(frame.begin(),frame.end(),q)) {
                List s=h;
                s.push_back(q);
                take(s);
            }
    }
    return out;
}

// Exponents of homogeneous monomials. For L total labels, use test
// polynomials of degree 16-L, omitting two factors at the search stage
// and one in the final matrix. No truncation of exponents is needed.
vector<Four> powers(int degree) {
    vector<Four> out;
    for (int i=0;i<=degree;++i)
    for (int j=0;j<=degree-i;++j)
    for (int k=0;k<=degree-i-j;++k)
        out.push_back({i,j,k,degree-i-j-k});
    return out;
}
int eval(const Four& a,const Four& e) {
    int x=1;
    for (int j=0;j<4;++j) for (int k=0;k<e[j];++k) x=x*a[j]%5;
    return x;
}
struct Totals {
    long long prefixes=0, zero=0;
    array<long long,15> ranks{};
};
struct Search {
    int L, cap, b, weights[125]={}, counts[125][5]={};
    int startProduct[125]={}, orbit[125]={}, pick[9]={};
    Mask allowed[125]={};
    Totals stats;
    vector<Four> tests, products, derivatives;
    int index[20][4][4]={};
    // Each entry stores up to 56 residues, eight per machine word.
    std::uint64_t terms[125][5][5][7]={};
    List nonzero;
    explicit Search(int len) : L(len),cap(len-11) {
        tests=powers(16-L);
        products=powers(18-L);
        derivatives=powers(17-L);
        require(products.size()<=56 && derivatives.size()<=35 && tests.size()<=20);
        for (int i=0;i<int(tests.size());++i)
        for (int j=0;j<4;++j) for (int k=0;k<4;++k) {
            Four e=tests[i];
            ++e[j]; ++e[k];
            auto it=std::find(products.begin(),products.end(),e);
            require(it!=products.end());
            index[i][j][k]=int(it-products.begin());
        }
        for (int h : pg) for (int u=0;u<5;++u) {
            Four a={v[h][0],v[h][1],v[h][2],u};
            for (int i=0;i<int(products.size());++i) {
                int x=eval(a,products[i]);
                for (int j=1;j<5;++j)
                    terms[h][u][j][i/8]|=std::uint64_t(x*j%5)<<(8*(i%8));
            }
        }
    }
    void inspect(int x,int y,const List& H) {
        int n=L-b;
        pick[n-2]=x; pick[n-1]=y;
        for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
            int a=pick[i],d=pick[j],r=weights[norm[minusV[a][d]]];
            for (int k=0;k<n;++k) r+=int((join[a][d]>>pick[k])&1);
            if (r>cap) return;
        }
        for (int h : pg)
            if (dot[h][x]==dot[h][y] && counts[h][dot[h][x]]+2>b) return;
        ++stats.zero;

        // Column i uses the product omitting exactly position i.
        int M[35][14]={};
        auto evaluate=[&](int h,int u) {
            Four a={v[h][0],v[h][1],v[h][2],u};
            int D[14]={},zeros=0;
            for (int i=0;i<L;++i) {
                D[i]=i<b ? dot[h][H[i]] : (dot[h][pick[i-b]]+u)%5;
                zeros+=!D[i];
            }
            if (zeros>1) return;
            for (int i=0;i<L;++i) if (!zeros || !D[i]) {
                int x1=1;
                for (int j=0;j<L;++j) if (j!=i) x1=x1*D[j]%5;
                for (int j=0;j<int(derivatives.size());++j)
                    M[j][i]+=x1*eval(a,derivatives[j]);
            }
        };
        for (int h : pg) for (int u=0;u<5;++u) evaluate(h,u);
        evaluate(0,1);
        int rows=int(derivatives.size()),r=0;
        for (int i=0;i<rows;++i) for (int j=0;j<L;++j) M[i][j]%=5;
        for (int j=0;j<L;++j) {
            int k=r;
            while (k<rows && !M[k][j]) ++k;
            if (k==rows) continue;
            std::swap(M[r],M[k]);
            for (int i=r+1;i<rows;++i) if (M[i][j]) {
                int c=5-M[i][j]*inv[M[r][j]]%5;
                for (int l=j;l<L;++l) M[i][l]=(M[i][l]+c*M[r][l])%5;
            }
            ++r;
        }
        require(r>=6 && r<=L-4);
        ++stats.ranks[r];
    }
    void pairs(int n,Mask left,const List& H) {
        ++stats.prefixes;
        std::uint64_t sum[7]={};
        // (0,0,0,1) and the terms u=0 vanish because H and the affine
        // origin are present. At most 4*15 terms, each byte <=4.
        for (int h : nonzero) for (int u=1;u<5;++u) {
            int k=startProduct[h];
            for (int j=0;j<n && k;++j) k=k*(u+dot[h][pick[j]])%5;
            if (k) for (int i=0;i<7;++i) sum[i]+=terms[h][u][k][i];
        }
        int value[56];
        for (int i=0;i<int(products.size());++i)
            value[i]=int((sum[i/8]>>(8*(i%8)))&255)%5;

        // With x fixed each test is one affine equation for y.
        for (Mask xs=left;xs;xs&=xs-1) {
            int x=first(xs);
            Four a={v[x][0],v[x][1],v[x][2],1};
            Mask ys=left&(bit(x)-1)&allowed[x];
            for (int i=0;ys && i<int(tests.size());++i) {
                int h=0,r=0;
                for (int j=3;j>=0;--j) {
                    int z=0;
                    for (int k=0;k<4;++k) z+=value[index[i][j][k]]*a[k];
                    if (j==3) r=(100-z)%5;
                    else h=5*h+z%5;
                }
                ys&=level[h][r];
            }
            while (ys) {
                inspect(x,first(ys),H);
                ys&=ys-1;
            }
        }
    }
    void extend(int n,Mask choices,int x,const List& H) {
        choices&=allowed[x];
        pick[n]=x;
        for (int i=0;i<n;++i)
            if (cap==2 || weights[norm[minusV[x][pick[i]]]])
                choices&=~join[x][pick[i]];
        for (int h : pg)
            if (++counts[h][dot[h][x]]==b) choices&=~level[h][dot[h][x]];
        if (n+1==L-b-2) {
            if (size(choices)>=2) pairs(n+1,choices,H);
        } else {
            while (size(choices)>=L-b-n-1) {
                int p=first(choices);
                choices&=choices-1;
                extend(n+1,choices,p,H);
            }
        }
        for (int h : pg) --counts[h][dot[h][x]];
    }
    void initialPair(int d,const Horizon& H) {
        // Stabilize {0,d}, allowing its endpoints to be interchanged.
        int least[125];
        std::iota(least,least+125,0);
        for (auto M : H.stabilizer) {
            int y=transformPoint(M,d);
            if (norm[y]!=d) continue;
            int c=1;
            while (c<5 && scale[c][y]!=d) ++c;
            require(c<5);
            for (int x=0;x<125;++x) {
                int a=scale[c][transformPoint(M,x)];
                least[x]=std::min({least[x],a,minusV[d][a]});
            }
        }
        for (int x=0;x<125;++x) {
            allowed[x]=0;
            for (int y=0;y<125;++y) if (x!=y) {
                int a=norm[minusV[x][y]];
                if (orbit[a]>=d && weights[a]+2<=cap) allowed[x]|=bit(y);
            }
        }
        pick[0]=0; pick[1]=d;
        Mask left=allowed[0]&allowed[d];
        if (cap==2 || weights[d]) left&=~join[0][d];
        for (int h : pg) {
            ++counts[h][0]; ++counts[h][dot[h][d]];
            for (int i=0;i<5;++i) if (counts[h][i]==b) left&=~level[h][i];
        }
        for (int i=0;i<125;++i) if (least[i]==i && (left&bit(i))) {
            Mask next=0;
            for (int j=0;j<125;++j) if (j!=i && least[j]>=i) next|=bit(j);
            extend(2,left&next,i,H.points);
        }
        for (int h : pg) {
            --counts[h][0]; --counts[h][dot[h][d]];
        }
    }
    void run(int sizeAtInfinity,bool doubled) {
        stats={};
        b=sizeAtInfinity;
        auto cases=horizons(b,doubled,cap);
        for (const Horizon& H : cases) {
            nonzero.clear();
            std::fill(weights,weights+125,0);
            for (int x : H.points) ++weights[x];
            for (int h : pg) {
                int m=0,x=1;
                for (int a : H.points) {
                    m+=!dot[h][a];
                    x=x*dot[h][a]%5;
                }
                require(m<=cap);
                if (x) nonzero.push_back(h);
                startProduct[h]=x;
                for (int i=0;i<5;++i) counts[h][i]=m;
                orbit[h]=h;
                for (const auto& M : H.stabilizer)
                    orbit[h]=std::min(orbit[h],norm[transformPoint(M,h)]);
            }
            require(nonzero.size()<=15);
            for (int h : pg)
                if (orbit[h]==h && weights[h]+2<=cap) initialPair(h,H);
        }
        std::cout<<L<<" "<<b<<" "<<doubled<<" "<<cases.size()<<" "
                 <<stats.prefixes<<" "<<stats.zero;
        for (int i=6;i<=10;++i) std::cout<<" "<<stats.ranks[i];
        std::cout<<std::endl;
    }
};
}

int main() {
    geometry();
    Search small(13),large(14);
    small.run(4,false);
    small.run(5,false);
    large.run(5,false);
    large.run(6,false);
    large.run(6,true);
}
