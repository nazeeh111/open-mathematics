// A second enumeration in Z[z,w], z^6+...+1 = w^2+w+1 = 0.
// c++ -std=c++17 -O3 heptagon.cpp -o check
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using Row = std::array<int,12>; // index 2*i+j represents z^i w^j
using List = std::vector<Row>;

static void check(bool ok) {
    if (!ok) throw std::runtime_error("certificate failed");
}
static int mod(int x,int p) {return (x%p+p)%p;}
static void add(Row& a,int i,int j,int c) {
    i=mod(i,7); j=mod(j,3);
    for (int k=0;k<6;++k) for (int l=0;l<2;++l)
        a[2*k+l]+=c*((i==k)-(i==6))*((j==l)-(j==2));
}
static Row product(Row a,Row b) {
    Row r{};
    for(int i=0;i<12;++i) for(int j=0;j<12;++j)
        if(a[i] && b[j]) add(r,i/2+j/2,i%2+j%2,a[i]*b[j]);
    return r;
}
static Row reduced(Row a,int p) {
    for(auto& x:a) x=mod(x,p);
    return a;
}
static int dot(Row a,Row x,int p) {
    int s=0;
    for(int i=0;i<12;++i) s+=a[i]*x[i];
    return mod(s,p);
}
static Row eval_weights(Row f,int p) {
    // z = xi^6, w = xi^14. Extend L(xi^i) by Phi_42.
    int v[45]{};
    for(int i=0;i<12;++i) v[i]=f[i];
    for(int i=12;i<45;++i)
        v[i]=mod(-v[i-1]+v[i-3]+v[i-4]-v[i-6]+v[i-8]+v[i-9]-v[i-11]-v[i-12],p);
    Row out{};
    for(int i=0;i<12;++i) out[i]=v[(i/2)*6+(i%2)*14];
    return out;
}
static List orbit(Row v) {
    List out;
    for(int i=0;i<7;++i) for(int j=0;j<3;++j) {
        Row e{}; add(e,i,j,1);
        out.push_back(product(v,e));
    }
    return out;
}
static Row at_seven(Row a) {
    // z=1-T. In characteristic seven the relation is T^6=0.
    // Start with the top two coefficients, which occur in more constraints.
    Row v{};
    for(int i=0;i<6;++i) {
        int binom=1;
        for(int k=0;k<=i;++k) {
            for(int j=0;j<2;++j) v[2*(5-k)+j]+=binom*a[2*i+j];
            binom=-binom*(i-k)/(k+1);
        }
    }
    return reduced(v,7);
}

struct Search {
    int p;
    List end[12];
    Row x{};
    uint64_t visited=0;
    explicit Search(int modulus) : p(modulus) {}
    void insert(Row v) {
        int i=11;
        while(i>=0 && v[i]==0) --i;
        check(i>=0);
        end[i].push_back(v);
    }
    bool feasible(int i) {
        if(i==12) return true;
        ++visited;
        for(int c=0;c<p;++c) {
            x[i]=c;
            bool ok=true;
            for(auto const& v:end[i]) {
                int s=0;
                for(int j=0;j<=i;++j) s+=v[j]*x[j];
                if(s%p==0) {ok=false; break;}
            }
            if(ok && feasible(i+1)) return true;
        }
        return false;
    }
};


// Convert from the mixed basis to powers of xi. The point set is defined in
// this latter basis. Keep the signs and the order of the 105 paths fixed.
static Row advance(Row v) {
    const Row phi{1,1,0,-1,-1,0,1,0,-1,-1,0,1};
    const int c=v[11];
    for(int i=11;i>=0;--i) v[i]=(i?v[i-1]:0)-c*phi[i];
    return v;
}
static Row power_basis(Row a) {
    Row r{};
    for(int i=0;i<12;++i) {
        Row v{}; v[0]=a[i];
        for(int j=0;j<6*(i/2)+14*(i%2);++j) v=advance(v);
        for(int j=0;j<12;++j) r[j]+=v[j];
    }
    return r;
}

static void core(std::set<Row>& points, Row x={}, int j=0, int budget=7) {
    if(j==12) {
        // Both extra increments may use the same axis, or be omitted.
        for(int i=-1;i<12;++i) for(int h=i;h<12;++h) {
            Row y=x;
            if(i>=0) ++y[i];
            if(h>=0) ++y[h];
            points.insert(y);
        }
        return;
    }
    for(int c=0;c<budget;++c) {
        x[j]=c;
        core(points,x,j+1,budget/(1+c));
    }
}
static int evaluate(Row a,int t) {
    int v=0;
    for(int i=11;i>=0;--i) v=mod(v*t+a[i],43);
    return v;
}
// The exact norm in the mixed basis. xi = -z^6 w^2.
static Row squared(Row a) {
    Row u{},v{};
    for(int i=0;i<12;++i) {
        int c=(i%2 ? -1 : 1)*a[i];
        add(u,6*i,2*i,c); add(v,-6*i,-2*i,c);
    }
    return product(u,v);
}
static void sample(const List& levels) {
    std::set<Row> points;
    core(points);
    check(points.size()==8204);
    for(Row level:levels) {
        Row v=power_basis(level);
        for(int r=0;r<21;++r) {
            Row x{};
            for(int j=0;j<12;++j)
                while(x[j]!=v[j]) {
                    x[j]+=v[j]>0 ? 1 : -1;
                    points.insert(x);
                }
            v=advance(v);
        }
    }
    check(points.size()==9190);
    List pts(points.begin(),points.end());
    const int n=static_cast<int>(pts.size());
    // Test every pair. Reduction at 3 in F43 (a primitive 42nd root)
    // only discards impossible pairs. The inverse root is 29.
    Row unity{}; unity[0]=1;
    Row y=unity;
    for(int i=1;i<42;++i) {
        y=advance(y);
        check(evaluate(y,3)!=1);
    }
    check(advance(y)==unity);
    Row cyclo{1,1,0,-1,-1,0,1,0,-1,-1,0,1};
    for(int t:{3,29}) {
        int s=1;
        for(int i=0;i<12;++i) s=s*t%43;
        check((evaluate(cyclo,t)+s)%43==0);
    }
    Row target=power_basis(levels[0]);
    const auto norm=squared(target);
    std::vector<int> f,g;
    for(auto x:pts) {f.push_back(evaluate(x,3)); g.push_back(evaluate(x,29));}
    int pair=evaluate(target,3)*evaluate(target,29);
    int m=0;
    std::vector<std::set<int>> links(n);
    for(int i=0;i<n;++i) for(int j=0;j<i;++j) {
        if(((f[i]-f[j])*(g[i]-g[j])-pair)%43) continue;
        Row diff{};
        for(int k=0;k<12;++k) diff[k]=pts[i][k]-pts[j][k];
        if(squared(diff)==norm) {
            ++m;
            links[i].insert(j);
            links[j].insert(i);
        }
    }
    check(m==1594);
    int triangles=0;
    for(int i=0;i<n;++i) for(int j:links[i]) if(j<i)
        for(int k:links[j]) if(k<j && links[i].count(k)) ++triangles;
    check(triangles==369);
    std::set<int> left;
    for(int i=0;i<n;++i) left.insert(i);
    while(!left.empty()) {
        auto it=left.begin();
        while(it!=left.end() && links[*it].size()>2) ++it;
        check(it!=left.end());
        for(int j:links[*it]) links[j].erase(*it);
        left.erase(it);
    }
    std::cout<<n<<" points, "<<n*(n-1)/2<<" pairs, "<<m<<" edges, "<<triangles
             <<" triangles. Degeneracy two."<<std::endl;
}

int main() {
    Row one{},pi{},a{},b{};
    add(one,0,0,1);
    add(pi,0,0,1); add(pi,1,0,-1);
    // a=(1-z)delta = z^4-w*z*(1+z^2+z^4+z^6).
    add(a,4,0,1);
    for(int j=0;j<4;++j) add(a,2*j+1,1,-1);
    for(int i=0;i<12;++i) add(b,1-i/2,-(i%2),-a[i]);
    check(product(a,b)==product(pi,pi));
    List levels{product(pi,pi),product(a,pi),product(b,pi),product(a,a),product(b,b)};
    sample(levels);
    for(int p:{4,5,6,7}) {
        Row inv{};
        if(p!=7) {
            int q=1;
            while((7*q)%p!=1) ++q;
            for(int i=0;i<7;++i) add(inv,i,0,-q*i);
            inv=reduced(inv,p);
            check(reduced(product(inv,pi),p)==one);
        }
        Search search(p);
        for(auto level:levels) for(auto v:orbit(level))
            search.insert(p==7 ? at_seven(v) : reduced(product(product(v,inv),inv),p));
        check(!search.feasible(0));
        std::cout<<"No cyclic map of order "<<p<<", visited "<<search.visited<<" prefixes"<<std::endl;
    }
    Row inv{};
    for(int i=0;i<7;++i) add(inv,i,0,-i);
    Row delta=reduced(product(inv,a),6);
    auto six=eval_weights({4,4,2,4,5,2,4,5,1,3,5,4},6);
    Row binary[3]{};
    int n=0;
    for(int mask:{23,46,4033}) {
        Row v{};
        for(int i=0;i<12;++i) v[i]=(mask>>i)&1;
        binary[n++]=eval_weights(v,2);
    }
    Row d=one;
    List changes;
    for(int i=0;i<4;++i) {
        for(auto v:orbit(d)) {
            check(dot(v,six,6)!=0);
            if(i==3) continue;
            check(dot(v,binary[0],2)||dot(v,binary[1],2)||dot(v,binary[2],2));
            changes.push_back(reduced(v,2));
        }
        d=reduced(product(d,delta),6);
        if(i==2) {
            Row target{}; add(target,0,2,1); // xi^7=-w^2
            check(reduced(d,2)==reduced(target,2));
        }
    }
    std::vector<uint64_t> zeros;
    for(int mask=0;mask<4096;++mask) {
        Row v{};
        for(int i=0;i<12;++i) v[i]=(mask>>i)&1;
        uint64_t z=0;
        for(auto u:changes) z=2*z+(dot(u,v,2)==0);
        for(auto h:zeros) check((z&h)!=0);
        check(z!=0);
        zeros.push_back(z);
    }
    std::cout<<"No Klein four map. Both upper maps verified."<<std::endl;
}
