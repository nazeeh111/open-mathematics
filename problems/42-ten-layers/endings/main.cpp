// Necessary test for six remaining layers A,B,C,D,V,F. C++17.
// Standard input: one case per line, width then optional opening mate strings.
// Letters A..R name wires, idles name themselves. Output "open" is inconclusive.
// Optionally follow the opening with | and six witness mate strings.
// The --rounds N option stops after N full passes, without changing what an exclusion means.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using std::vector;
using std::string;
using Word = std::uint64_t;
using Column = vector<Word>;
using Shapes = std::bitset<320>;
constexpr int max_width = 18;

void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or broken invariant");
}
int flag(int i) { return 1 << i; }
int population(int v) { return __builtin_popcount(unsigned(v)); }
int low(int v) { return __builtin_ctz(unsigned(v)); }
Word ones(int b) { return b == 64 ? ~Word(0) : (Word(1) << b) - 1; }

struct Shape {
    int f, v;
};

// Enumerate the ordered sizes of the final pairs and singletons.
// Each entry between consecutive blocks counts their earlier comparisons.
// The deletion test needs only the support of these counts.
struct Generate {
    vector<Shape> result;
    int n;
    int sizes[max_width]{}, links[max_width+1]{}, contact[max_width]{};
    explicit Generate(int width) : n(width) { fill(0,0,0); }
    void submit(int blocks, int f, int v) {
        for (int i=0; i<blocks; ++i) {
            int used=links[i]+links[i+1];
            if (!used && sizes[i]==2) {
                if (i>0 && sizes[i-1]==1) return;
                if (i+1<blocks && sizes[i+1]==1) return;
            }
            if (i+1<blocks && used<sizes[i] &&
                links[i+1]+links[i+2]<sizes[i+1]) return;
        }
        if (blocks>1 && sizes[0]==2 && sizes[1]==1 && links[1]) return;
        if (n!=3 && blocks>1 && sizes[blocks-1]==2 &&
            sizes[blocks-2]==1 && links[blocks-1]) return;
        for (auto s:result) if (s.f==f && !(v&~s.v)) return;
        auto first=std::remove_if(result.begin(),result.end(),
            [&](Shape s){ return s.f==f && !(s.v&~v); });
        result.erase(first,result.end());
        result.push_back({f,v});
    }
    void connect(int k, int blocks, int f, int v) {
        if (k==blocks) {
            links[k]=0;
            submit(blocks,f,v);
            return;
        }
        int cap=std::min(sizes[k],sizes[k-1]-links[k-1]);
        for (int i=0; i<=cap; ++i) {
            links[k]=i;
            connect(k+1,blocks,f,v|(i?flag(contact[k]):0));
        }
    }
    void fill(int site, int k, int f) {
        if (site==n) {
            connect(1,k,f,0);
            return;
        }
        contact[k]=site;
        if (!k || sizes[k-1]!=1) {
            sizes[k]=1;
            fill(site+1,k+1,f);
        }
        if (site+1<n) {
            sizes[k]=2;
            fill(site+2,k+1,f|flag(site+1));
        }
    }
};

// The mask r indicates the levels for which a complementary column
// may be available. The table is indexed relative to the first level.
struct Policy {
    int start, query = 0, supply = 0;
    Shapes possible_without_lookup;
    vector<Shapes> permit;

    Policy(int interval, const vector<Shape>& shapes) {
        start = interval ? low(interval) : 0;
        int total = flag(population(interval));
        check(total<=128 && interval==((total-1)<<start));
        permit.resize(total);
        for (int t=0; t<int(shapes.size()); ++t) {
            auto [f,v] = shapes[t];
            int z = interval & ~f;
            bool unrestricted = population(z)<=2 && !(z & ~v);
            int possible = 0;
            for (int u=z; u; u&=u-1) {
                int k=low(u), below=z & (flag(k)-1), above=z ^ below ^ flag(k);
                if (population(below)>1 || population(above)>1) continue;
                if ((below|above)&~v) continue;
                possible |= flag(k);
            }
            if (unrestricted || possible) possible_without_lookup.set(t);
            supply |= possible;
            if (!unrestricted) query |= possible;
            for (int r=0; r<total; ++r)
                if (unrestricted || (possible & (r<<start))) permit[r].set(t);
        }
    }
};

// Input words are in order of increasing numbers of zeroes.
// The actual order within each level has no mathematical significance.
struct Image {
    int n, count, chunks;
    vector<int> level, begin;
    vector<Column> input;
    explicit Image(int n, const vector<string>& prefix) : n(n) {
        vector<int> words(flag(n));
        std::iota(words.begin(),words.end(),0);
        for (const auto& code:prefix) {
            check(code.size()==std::size_t(n));
            for (int i=0; i<n; ++i) {
                int j=code[i]-'A';
                check(j>=0 && j<n && code[j]=='A'+i);
                if (i<j) for (int& x:words)
                    if ((x&flag(i)) && !(x&flag(j))) x ^= flag(i)|flag(j);
            }
            std::sort(words.begin(),words.end());
            words.erase(std::unique(words.begin(),words.end()),words.end());
        }
        count=int(words.size());
        chunks=(count+63)/64;
        input.assign(n,Column(chunks));
        for (int k=0; k<=n; ++k) {
            begin.push_back(int(level.size()));
            for (int x:words) if (n-population(x)==k) {
                int pos=int(level.size());
                for (int i=0; i<n; ++i) if (x&flag(i))
                    input[i][pos/64]|= Word(1)<<(pos%64);
                level.push_back(k);
            }
            check(int(level.size())>begin.back());
        }
        begin.push_back(count);
    }
    int varies(const Column& col) const {
        int l=0, r=chunks-1;
        while (col[l]==~Word(0)) ++l;
        while (!col[r]) --r;
        int a=level[64*l+__builtin_ctzll(~col[l])];
        int b=level[64*r+63-__builtin_clzll(col[r])];
        return flag(b+1)-flag(a);
    }
    bool gate(const Column& a, const Column& b, Column& x, Column& y) const {
        Word active=0;
        for (int i=0; i<chunks; ++i) {
            active |= a[i]&~b[i];
            x[i]=a[i]&b[i];
            y[i]=a[i]|b[i];
        }
        return active!=0;
    }
    Word fingerprint(int wire, int k, const Column& c) const {
        Word h=k;
        for (int p=begin[k]/64; p*64<begin[k+1]; ++p) {
            int l=std::max(0,begin[k]-64*p);
            int r=std::min(64,begin[k+1]-64*p);
            Word y=(wire<k?c[p]:~c[p]) & (ones(r)^ones(l));
            h = (h ^ y) * Word(0x9e3779b97f4a7c15ULL);
            h = (h<<27) | (h>>37);
        }
        h ^= h>>29; h *= Word(0xbf58476d1ce4e5b9ULL);
        h ^= h>>31; h *= Word(0x94d049bb133111ebULL);
        return h ^ (h>>30);
    }
};

// Equal signed error lists at a level always hash identically.
// Collisions can only leave a spurious partner, never remove a real one.
struct Signs {
    static constexpr int exponent=20;
    Column array[2];
    Signs() { for (auto& a:array) a.resize(flag(exponent)); }
    void clear() { for (auto& a:array) std::fill(a.begin(),a.end(),0); }
    bool mark(bool side, Word h, bool insert) {
        Word& slot=array[side][h & (flag(exponent)-1)];
        Word mask=0;
        for (int p=exponent; p<=exponent+24; p+=6) mask |= Word(1)<<((h>>p)&63);
        if (insert) slot|=mask;
        return (slot&mask)==mask;
    }
};

// A source is a B output, naming its site i, the B and A mates j,a
// and the index of the other B output (itself for an idle).
struct Source {
    int i,j,a,other;
    Column value;
};

struct Test {
    int n;
    Image image;
    vector<Shape> shapes;
    Shapes all;
    vector<Source> src;
    vector<Shapes> alive, supported;
    vector<int> policies;
    vector<Policy> catalogue;
    Signs signs;
    std::uint64_t examined=0;
    Test(int n, const vector<string>& prefix) : n(n),image(n,prefix) {
        shapes=Generate(n).result;
        check(!shapes.empty() && shapes.size()<=all.size());
        for (int t=0;t<int(shapes.size());++t) all.set(t);
        policies.assign(flag(n),-1);
        for (int a=1; a<=n; ++a) for (int b=a; b<=n && b<=a+7; ++b) {
            int m=flag(b)-flag(a);
            if (policies[m]<0) {
                policies[m]=int(catalogue.size());
                catalogue.emplace_back(m,shapes);
            }
        }
        contexts();
        alive.assign(src.size(),all);
    }
    // Build all active A choices and all active B gates or idles.
    void contexts() {
        vector<vector<Column>> a(n,vector<Column>(n));
        Column x(image.chunks),y(image.chunks);
        for (int i=0;i<n;++i) {
            a[i][i]=image.input[i];
            for (int j=i+1;j<n;++j) if (image.gate(image.input[i],image.input[j],x,y)) {
                a[i][j]=x; a[j][i]=y;
            }
        }
        for (int i=0;i<n;++i) for (int p=0;p<n;++p) if (!a[i][p].empty()) {
            if (population(image.varies(a[i][p]))<=15)
                src.push_back({i,i,p,int(src.size()),a[i][p]});
            for (int j=i+1;j<n;++j) if (j!=p) for (int q=0;q<n;++q) {
                if (q==p || q==i || a[j][q].empty()) continue;
                if (!image.gate(a[i][p],a[j][q],x,y)) continue;
                if (population(image.varies(x))>15 || population(image.varies(y))>15) continue;
                int b=int(src.size());
                src.push_back({i,j,p,b+1,x});
                src.push_back({j,i,q,b,y});
            }
        }
    }
    // Two A declarations sharing a site must be the same pair.
    bool compatible(int p, int q) const {
        for (int a:{p,src[p].other}) for (int b:{q,src[q].other}) {
            const Source &u=src[a], &v=src[b];
            if (u.i==v.i) return false;
            if (u.a==v.i && v.a==u.i) continue;
            if (u.a==v.i || v.a==u.i || u.a==v.a) return false;
        }
        return true;
    }
    Shapes verify(int i, const Column& c, int m, bool collect) {
        check(m>=0 && m<flag(n) && policies[m]>=0);
        const auto& p=catalogue[policies[m]];
        int available=0;
        for (int levels=collect?p.supply:p.query; levels; levels&=levels-1) {
            int k=low(levels);
            if (signs.mark(collect?(i<k):(i>=k),image.fingerprint(i,k,c),collect))
                available|=flag(k);
        }
        return collect?p.possible_without_lookup:p.permit[available>>p.start];
    }
    void examine(int p, int q, const Column& a, const Column& b, bool collect) {
        int u=image.varies(a);
        if (population(u)>7) return;
        int v=p==q?u:image.varies(b);
        if (population(v)>7) return;
        ++examined;
        Shapes mask=alive[p]&alive[q];
        if (mask.none()) return;
        if (!collect && (mask&~(supported[p]&supported[q])).none()) return;
        mask &= verify(src[p].i,a,u,collect);
        if (p!=q) mask &= verify(src[q].i,b,v,collect);
        if (mask.none()) return;
        supported[p]|=mask;
        supported[q]|=mask;
    }
    struct Bundle {
        int i,l,r;
        vector<int> index;
    };
    bool opportunity(const Column& x,const Column& y,int k,bool ones_needed) const {
        int p0=image.begin[k],p1=image.begin[k+1];
        for(int k=p0/64;k*64<p1;k++){
            auto v=ones_needed? (x[k]&y[k]) : ~(x[k]|y[k]);
            if(k==p0/64)v &= ~ones(p0%64);
            if(k*64+64>p1)v &= ones(p1%64);
            if(v)return true;
        }
        return false;
    }
    vector<Bundle> packs;
    void build_packs(){
        std::map<std::array<int,3>,vector<int>> key;
        for(int j=0;j<int(src.size());j++){
            int i=src[j].i,z=image.varies(src[j].value);
            int l=z?low(z):i+1;
            int h=l+population(z);
            check(l<=i+1&&i+1<=h);
            key[{i,l,h}].push_back(j);
        }
        packs.clear();
        for(auto&x:key)packs.push_back({x.first[0],x.first[1],x.first[2],x.second});
    }
    void scan(bool collect) {
        if (collect) signs.clear();
        examined=0;
        supported.assign(src.size(),Shapes());
        if(packs.empty())build_packs();
        vector<Bundle> live;
        for(const auto&group:packs){
            Bundle keep{group.i,group.l,group.r,{}};
            for(auto j:group.index)if(alive[j].any())keep.index.push_back(j);
            if(keep.index.size())live.push_back(std::move(keep));
        }
        Column x(image.chunks),y(image.chunks);
        for(auto&a:live){
            for(int p:a.index)examine(p,p,src[p].value,src[p].value,collect);
            for(auto&b:live){
                if(a.i>=b.i||a.r<=b.l)continue;
                int l=std::min(a.l,b.l),h=std::max(a.r,b.r);
                if(h-l>15||a.i+1>l+7||b.i+1<h-7)continue;
                for(int p:a.index){
                    const auto&u=src[p].value;
                    for(int q:b.index){
                        const auto&v=src[q].value;
                        if(!compatible(p,q))continue;
                        if(h-l>=8 && (opportunity(u,v,l+7,true)||opportunity(u,v,h-8,false)))continue;
                        if(image.gate(u,v,x,y))examine(p,q,x,y,collect);
                    }
                }
            }
        }
    }
    // A complete A matching has as many smaller outputs as larger ones.
    // Even allowing B contexts to repeat, their signed contributions
    // must be able to sum to zero while covering n sites.
    Shapes balance() const {
        Shapes choice[3][5]{}, dp[max_width+1][max_width*2+1]{};
        auto score=[&](int p) {return int(src[p].i<src[p].a)-int(src[p].i>src[p].a);};
        for (int p=0;p<int(src.size());++p) if (p<=src[p].other && alive[p].any()) {
            int q=src[p].other;
            int count=p==q?1:2;
            int delta=score(p)+(p==q?0:score(q));
            choice[count][delta+2]|=alive[p];
        }
        dp[0][n]=all;
        for (int i=0;i<n;++i) for (int j=n-i;j<=n+i;++j)
            for (int c=1;c<=2&&i+c<=n;++c) for (int d=-c;d<=c;++d)
                dp[i+c][j+d]|=dp[i][j]&choice[c][d+2];
        return dp[n][n];
    }
    long shrink() {
        Shapes by_a[max_width][max_width]{};
        for (int p=0;p<int(src.size());++p) {
            const auto& s=src[p];
            by_a[s.i][s.a]|=supported[p]&supported[s.other];
        }
        for (int i=0;i<n;++i) {
            Shapes any;
            for (int j=0;j<n;++j) any|=by_a[i][j]&by_a[j][i];
            all&=any;
        }
        for (int p=0;p<int(src.size());++p) {
            const auto& s=src[p];
            const auto& t=src[s.other];
            alive[p]&=all&supported[p]&supported[s.other]&by_a[s.a][s.i]&by_a[t.a][t.i];
        }
        all&=balance();
        long count=0;
        for (auto& m:alive) count+=(m&=all).count();
        return count;
    }

    vector<int> required;
    Shapes trace;

    // Verify a positive control and follow every profile containing its
    // active last comparisons. This optional trace is used only for tests.
    void witness(const vector<string>& ending) {
        check(ending.size()==6);
        vector<Column> data=image.input;
        Column x(image.chunks), y(image.chunks);
        vector<vector<int>> active(6,vector<int>(n));
        for (int t=0;t<6;++t) {
            const string& code=ending[t];
            check(int(code.size())==n);
            std::iota(active[t].begin(),active[t].end(),0);
            for (int i=0;i<n;++i) {
                int j=code[i]-'A';
                check(j>=0 && j<n && code[j]=='A'+i);
                if (i<j && image.gate(data[i],data[j],x,y)) {
                    active[t][i]=j;
                    active[t][j]=i;
                    data[i]=x;
                    data[j]=y;
                }
            }
        }
        int f=0,v=0;
        for (int i=0;i<n;++i) {
            if (i>0) for (int j=0;j<image.chunks;++j)
                check(!(data[i-1][j]&~data[i][j]));
            if (active[5][i]>i) {
                check(active[5][i]==i+1);
                f|=flag(i+1);
            }
            if (active[4][i]>i) v|=flag(active[4][i]+1)-flag(i+1);
            int found=-1;
            for (int p=0;p<int(src.size());++p) {
                const auto& a=src[p];
                if (a.i==i && a.a==active[0][i] && a.j==active[1][i] &&
                    src[a.other].a==active[0][a.j]) {
                    check(found<0);
                    found=p;
                }
            }
            check(found>=0);
            required.push_back(found);
        }
        for (int t=0;t<int(shapes.size());++t)
            if (!(f&~shapes[t].f) && !(v&~(shapes[t].f|shapes[t].v))) trace.set(t);
        check(trace.any());
    }

    void run(int limit) {
        std::cout<<"n "<<n<<" words "<<image.count<<" shapes "<<shapes.size()
                 <<" B outputs "<<src.size()<<" trace "<<trace.count()<<std::endl;
        long prior=long(all.count())*long(src.size());
        for (long r=0;all.any() && (!limit || r<limit);++r) {
            long count=prior;
            for (bool collect:{true,false}) {
                scan(collect);
                count=shrink();
                for (int p:required) check((trace&~alive[p]).none());
                std::cout<<"  "<<r+1<<(collect?" collect":" require")
                         <<" records "<<examined<<" live shapes "<<all.count()
                         <<" labelled outputs "<<count<<std::endl;
                if (all.none()) break;
            }
            if (count==prior) break;
            check(count<prior);
            prior=count;
        }
        std::cout<<(all.none()?"excluded":"open")<<std::endl;
    }
};
}

int main(int argc,char** argv) {
    try {
        if (argc==2 && string(argv[1])=="--profiles") {
            for (int n=2;n<=max_width;n++)
                for (auto s : Generate(n).result)
                    std::cout<<n<<' '<<s.f<<' '<<s.v<<'\n';
            return 0;
        }
        int limit=0;
        if (argc>1) {
            check(argc==3 && string(argv[1])=="--rounds");
            limit=std::stoi(argv[2]);
            check(limit>0);
        }
        string line;
        while (std::getline(std::cin,line)) {
            std::istringstream stream(line);
            int n;
            check(bool(stream>>n) && n>=2 && n<=max_width);
            vector<string> prefix, ending;
            bool marker=false;
            string s;
            while (stream>>s) {
                if (s=="|") {check(!marker); marker=true;}
                else (marker?ending:prefix).push_back(s);
            }
            Test test(n,prefix);
            if (marker) test.witness(ending);
            test.run(limit);
        }
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
