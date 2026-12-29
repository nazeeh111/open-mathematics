// Independent necessary test for six remaining layers.
// A source is a declaration of the first two layers in a backward cone.
// One computation here carries up to 128 final shapes. Bit collisions
// in the table can retain spurious witnesses, never suppress a real one.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <utility>

namespace {
using std::vector;
using std::string;
using W = std::uint64_t;
using Labels = __uint128_t;
using Mask = unsigned;
constexpr int width = 18;
constexpr int batches = 16;
using Column = std::array<W, batches>;
using Row = std::array<unsigned char, width>;
constexpr Mask bit(int i) { return 1U << i; }
constexpr W tick(int i) { return W(1) << i; }
int pop(Mask v) { return __builtin_popcount(v); }
int first(Mask v) { return __builtin_ctz(v); }
int last(Mask v) { return 31 - __builtin_clz(v); }
int labels(Labels a) {
    return __builtin_popcountll(W(a)) + __builtin_popcountll(W(a>>64));
}
void ensure(bool x) {
    if (!x) throw std::runtime_error("invalid profile or schedule");
}

struct Shape {
    Mask last, earlier;
};
vector<Shape> shapes(int n) {
    vector<Shape> result;
    const Mask full = bit(n) - 2;
    auto maximal = [](Mask v, Mask set) {
        return !(v & (v << 1)) && !(set & ~(v | (v >> 1) | (v << 1)));
    };
    for (Mask a = 0; a < bit(n); a += 2) if (maximal(a, full)) {
        Mask free = full ^ a;
        for (Mask b = free;; b = (b-1) & free) {
            if (maximal(b, free)) result.push_back({a, b});
            if (!b) break;
        }
    }
    return result;
}

Row decode(const string &s, int n) {
    ensure(int(s.size()) == n);
    Row r{};
    for (int i = 0; i < n; ++i) {
        int j = s[i] - 'A';
        ensure(j >= 0 && j < n && s[j] - 'A' == i);
        r[i] = j;
    }
    return r;
}

struct Words {
    int n, m, chunks;
    Column in[width]{};
    Mask level[1024]{};
    Column at[width+1]{};
    int begin[width+1]{}, end[width+1]{};

    Words(int n, const vector<Row> &prefix) : n(n) {
        vector<Mask> states;
        for (Mask i = 0; i < bit(n); i++) states.push_back(i);
        for (const auto &r : prefix) {
            for (int i = 0; i < n; ++i) if (i < r[i]) {
                Mask a = bit(i) | bit(r[i]);
                for (Mask &x : states) if ((x & a) == bit(i)) x ^= a;
            }
            std::sort(states.begin(), states.end());
            states.erase(std::unique(states.begin(), states.end()), states.end());
        }
        m = int(states.size());
        ensure(m <= batches*64);
        chunks = (m+63)/64;
        std::sort(states.begin(), states.end(), [](Mask x, Mask y) {
            return pop(x) == pop(y) ? x > y : pop(x) > pop(y);
        });
        for (int i = 0; i < m; ++i) {
            Mask x = states[i];
            int k = n-pop(x);
            level[i] = bit(k);
            if (!i || level[i] != level[i-1]) begin[k] = i/64;
            end[k] = i/64+1;
            at[k][i/64] |= tick(i%64);
            for (; x; x &= x-1) in[first(x)][i/64] |= tick(i%64);
        }
    }

    // Return the affected zero counts as bits 1 through n-1.
    Mask interval(const Column &c) const {
        int a = 0, b = chunks-1;
        while (c[a] == ~W(0)) ++a;
        while (!c[b]) --b;
        return (level[64*b+63-__builtin_clzll(c[b])] << 1)
              - level[64*a+__builtin_ctzll(~c[a])];
    }
    bool exchange(const Column &a, const Column &b, Column &l, Column &r) const {
        W changed = 0;
        for (int z = 0; z < chunks; ++z) {
            W x = a[z], y = b[z];
            l[z] = x & y;
            r[z] = x | y;
            changed |= x & ~y;
        }
        return changed != 0;
    }
    W signature(const Column &c, int i, int k) const {
        W hash = k+99;
        for (int j = begin[k]; j < end[k]; ++j) {
            W x = (i<k ? c[j] : ~c[j]) & at[k][j];
            hash = (hash ^ x) * W(0x8aba3e9d6ffb61c5ULL);
            hash ^= hash >> 29;
        }
        return hash * W(0xdde8932dc1c65f27ULL);
    }
};

struct Permit {
    Labels any = 0, plain = 0;
    Mask possible = 0, required = 0;
    Labels each[width]{};

    Permit(Mask interval, const vector<Shape> &list) {
        for (int t = 0; t < int(list.size()); ++t) {
            auto [f, v] = list[t];
            Mask outside = interval & ~f;
            int count = pop(outside);
            if (count > 3 || pop(outside & ~v) > 1) continue;
            Labels label = Labels(1) << t;
            bool free = !(outside & ~v) && count <= 2;
            if (free) plain |= label;
            for (Mask a = outside; a; a &= a-1) {
                int k = first(a);
                Mask rest = outside ^ bit(k);
                if (rest & ~v) continue;
                if (count == 3 && (first(outside) == k || last(outside) == k)) continue;
                each[k] |= label;
                possible |= bit(k);
                if (!free) required |= bit(k);
                any |= label;
            }
        }
        any |= plain;
    }
};

// Two independent arrays of bits. Use only a deterministic containment
// check. Memory is constant regardless of the number of local choices.
struct Table {
    static constexpr int size = 1 << 20;
    vector<W> presence[2];
    vector<Labels> masks[2];
    void restart() {
        for (int i : {0,1}) {
            presence[i].assign(size, 0);
            masks[i].assign(size/4, 0);
        }
    }
    static W spread(W v) {
        return tick((v >> 20) & 63) | tick((v >> 26) & 63)
             | tick((v >> 32) & 63) | tick((v >> 38) & 63)
             | tick((v >> 44) & 63) | tick((v >> 50) & 63);
    }
    void add(bool side, W key, Labels v) {
        presence[side][key & (size-1)] |= spread(key);
        masks[side][(key >> 32) & (size/4-1)] |= v;
    }
    Labels get(bool side, W key) const {
        if (spread(key) & ~presence[side][key & (size-1)]) return 0;
        return masks[side][(key >> 32) & (size/4-1)];
    }
};

struct Source {
    int i,j,a,b,partner;
    Mask pair, region;
    Mask in1, in2;
    int lo, hi;
    Labels initial, next;
    Column bits;
    bool idle() const { return i == j; }
};

struct Inputs {
    int position, other;
    Column bits;
};
struct Block {
    int lo, hi;
    vector<int> members;
};

struct Test {
    const Words &x;
    vector<Shape> types;
    vector<Permit> ways;
    vector<int> index;
    vector<Source> states;
    vector<Block> by[width];
    Table table;
    int n;
    Labels surviving, wanted = 0;
    vector<int> chosen;

    Test(const Words &image, const vector<Shape>& shapes) :
        x(image), types(shapes), n(x.n) {
        ensure(!types.empty() && types.size() <= 128);
        surviving = types.size() == 128 ? ~Labels(0) : (Labels(1) << types.size())-1;
        index.assign(bit(n), -1);
        for (int l = 1; l <= n; l++) for (int r = l; r <= n && r < l+8; r++) {
            Mask key = bit(r)-bit(l);
            index[key] = int(ways.size());
            ways.emplace_back(key, types);
        }
        generate();
    }

    void insert(const Inputs &a, const Inputs &b, const Column &z, int other) {
        int i = a.position, j = b.position;
        Mask span = x.interval(z), uv = bit(i) | bit(j);
        Mask t = bit(i) | bit(a.other), s = bit(j) | bit(b.other);
        int lo = span ? first(span) : i+1, hi = lo+pop(span);
        ensure(lo <= i+1 && i+1 <= hi);
        int p = int(states.size());
        states.push_back({i,j,a.other,b.other,other,uv,t | s,t,s,
                          lo,hi,surviving,0,z});
        auto &list = by[i];
        for (Block& k : list) if (k.lo == lo && k.hi == hi) {
            k.members.push_back(p);
            return;
        }
        list.push_back({lo,hi,{p}});
    }

    void generate() {
        Column left{}, right{};
        vector<Inputs> at[width];
        for (int i = 0; i < n; ++i) {
            at[i].push_back({i,i,x.in[i]});
            for (int j = i+1; j < n; ++j)
                if (x.exchange(x.in[i], x.in[j], left, right)) {
                    at[i].push_back({i,j,left});
                    at[j].push_back({j,i,right});
                }
        }
        for (int i = 0; i < n; ++i) for (const Inputs &a : at[i]) {
            if (pop(x.interval(a.bits)) <= 15)
                insert(a, a, a.bits, int(states.size()));
            for (int j = i+1; j < n; ++j) for (const Inputs &b : at[j]) {
                if ((bit(a.position) | bit(a.other)) & (bit(b.position) | bit(b.other)))
                    continue;
                if (!x.exchange(a.bits, b.bits, left, right)) continue;
                if (pop(x.interval(left)) > 15 || pop(x.interval(right)) > 15) continue;
                int p = int(states.size());
                insert(a, b, left, p+1);
                insert(b, a, right, p);
            }
        }
    }

    // The outputs of one B edge are never compared to one another.
    // Two distinct B choices may share an A edge but not a single endpoint.
    static bool compatible(const Source& a, const Source& b) {
        if (!(a.region & b.region)) return true;
        if (a.pair & b.pair) return false;
        if ((a.in1 & b.region) && a.in1 != b.in1 && a.in1 != b.in2) return false;
        return !(a.in2 & b.region) || a.in2 == b.in1 || a.in2 == b.in2;
    }
    Labels receive(const Permit &p, const Column &c, int i, Labels needed) const {
        Labels answer = p.plain & needed;
        Mask m = p.required;
        while (m && answer != needed) {
            int k = first(m);
            m &= m-1;
            Labels add = needed & ~answer & p.each[k];
            if (add) answer |= add & table.get(i >= k, x.signature(c, i, k));
        }
        return answer;
    }
    void send(const Permit &p, const Column &c, int i, Labels keep) {
        for (Mask m = p.possible; m; m &= m-1) {
            int k = first(m);
            Labels add = keep & p.each[k];
            if (add) table.add(i < k, x.signature(c, i, k), add);
        }
    }
    std::uint64_t tested = 0;

    template<bool collect>
    void process(Source &a, Source &b, const Column& low, const Column& high) {
        Mask m = x.interval(low), v = &a == &b ? m : x.interval(high);
        int p = index[m], q = index[v];
        if (p < 0 || q < 0) return;
        tested++;
        const Permit &u = ways[p], &w = ways[q];
        Labels active = a.initial & b.initial & u.any & w.any;
        if (!active) return;
        if (collect) {
            send(u, low, a.i, active);
            if (&a != &b) send(w, high, b.i, active);
        } else {
            active &= ~(a.next & b.next);
            if (!active) return;
            active = receive(u, low, a.i, active);
            if (active && &a != &b) active = receive(w, high, b.i, active);
        }
        a.next |= active;
        b.next |= active;
    }

    // A level with simultaneous ones forces the smaller output to be one.
    // A level with simultaneous zeroes forces the larger output to be zero.
    template<bool high>
    bool overflow(const Column& a, const Column& b, int k) const {
        for (int z = x.begin[k]; z < x.end[k]; z++) {
            W h = high ? a[z] & b[z] : ~(a[z] | b[z]);
            if (h & x.at[k][z]) return true;
        }
        return false;
    }

    template<bool collect>
    void scan() {
        tested = 0;
        if (collect) table.restart();
        for (auto &s : states) s.next = 0;
        Column out{}, other{};
        for (int i = 0; i < n; i++) for (auto& group : by[i]) {
            auto& list = group.members;
            list.erase(std::remove_if(list.begin(),list.end(),
                [&](int v){return !states[v].initial;}),list.end());
        }
        for (int i = 0; i < n; i++) for (const auto& left : by[i]) {
            for (int p : left.members) {
                auto &a = states[p];
                process<collect>(a,a,a.bits,a.bits);
            }
            if (left.members.empty()) continue;
            for (int j = i+1; j < n; ++j) for (const auto& right : by[j]) {
                if (right.members.empty() || left.hi <= right.lo) continue;
                int l = std::min(left.lo, right.lo), r = std::max(left.hi, right.hi);
                if (i+1 > l+7 || j+1 < r-7 || r-l>15) continue;
                for (int p : left.members) {
                    auto& a = states[p];
                    if (!collect && !(a.initial & ~a.next)) {
                        // This position may still have to support a partner.
                        bool complete = true;
                        for (int q : right.members) {
                            const auto& b = states[q];
                            if (a.initial & b.initial & ~b.next) { complete = false; break; }
                        }
                        if (complete) continue;
                    }
                    for (int q : right.members) {
                        auto& b = states[q];
                        if (!collect && !(a.initial & b.initial & ~(a.next & b.next))) continue;
                        if (!compatible(a,b)) continue;
                        if (r-l>=8 && (overflow<true>(a.bits,b.bits,l+7) ||
                                       overflow<false>(a.bits,b.bits,r-8))) continue;
                        if (!x.exchange(a.bits,b.bits,out,other)) continue;
                        process<collect>(a,b,out,other);
                    }
                }
            }
        }
    }

    int count(const Source &s) const { return (s.a > s.i) - (s.a < s.i); }
    // The two orientations on an A edge cancel. Require a decomposition
    // of n sites with signed excess zero into allowed B choices.
    void balance() {
        Labels allowed[3][5]{}, dp[width+1][2*width+1]{};
        for (const auto& s : states) if (s.i <= s.j) {
            int sign = count(s) + (s.idle() ? 0 : count(states[s.partner]));
            allowed[s.idle() ? 1 : 2][sign+2] |= s.initial;
        }
        dp[0][n] = surviving;
        for (int t = 1; t <= n; t++) for (int z = -t; z <= t; z++)
            for (int k = 1; k <= std::min(2,t); k++) for (int a = -k; a <= k; a++)
                if (std::abs(z-a)<=t-k)
                    dp[t][n+z] |= dp[t-k][n+z-a] & allowed[k][a+2];
        surviving &= dp[n][n];
    }

    // Optional global consistency. Choose the A matching first, then all
    // supported B matchings. A truncated test discards nothing.
    struct Consistency {
        Test &problem;
        Mask domain[width]{};
        vector<int> incident[width][width];
        vector<char> valid;
        Row a{};
        vector<signed char> memo;
        long allowance;
        bool truncated = false;
        Mask b[width]{};
        int id[width][width]{};
        bool some = false;
        explicit Consistency(Test &test, int steps) :
            problem(test), valid(test.states.size()), memo(bit(test.n)), allowance(steps) {}

        bool alive(int p) const {
            const auto &s = problem.states[p];
            return a[s.j] == s.b;
        }
        bool fill(Mask free) {
            if (!free) return true;
            if (memo[free]) return memo[free] > 0;
            int i = first(free);
            bool ok = false;
            if (--allowance < 0) {truncated = true; return false;}
            for (Mask z = b[i] & free; z; z &= z-1) {
                int j = first(z);
                if (!fill(free & ~(bit(i)|bit(j)))) continue;
                int p = id[i][j];
                valid[p] = valid[problem.states[p].partner] = true;
                ok = true;
            }
            memo[free] = ok ? 1 : -1;
            return ok;
        }

        void choose(Mask free) {
            int n = problem.n;
            if (truncated) return;
            if (!free) {
                for (int i = 0; i < n; i++) {
                    b[i]=0;
                    for (int k : incident[i][a[i]]) {
                        if (--allowance < 0) {truncated = true;return;}
                        if (alive(k)) {
                            int j = problem.states[k].j;
                            b[i] |= bit(j); id[i][j] = k;
                        }
                    }
                    if (!b[i]) return;
                }
                std::fill(memo.begin(), memo.end(), 0);
                if (fill(bit(n)-1)) some = true;
                return;
            }
            int i = first(free);
            for (Mask z = free; z; z &= z-1)
                if (pop(domain[first(z)]&free) < pop(domain[i]&free)) i = first(z);
            for (Mask z = domain[i] & free; z; z &= z-1) {
                int j = first(z);
                a[i] = j; a[j] = i;
                Mask next = free & ~(bit(i)|bit(j));
                bool works = true;
                for (Mask left = (bit(n)-1)^next; left; left &= left-1) {
                    int u = first(left);
                    bool found = false;
                    for (int k : incident[u][a[u]]) {
                        if (--allowance < 0) {truncated = true;return;}
                        auto &s = problem.states[k];
                        if (next & bit(s.j)) found = next & bit(s.b);
                        else found = alive(k);
                        if (found) break;
                    }
                    if (!found) {works = false;break;}
                }
                if (works) choose(next);
                if (truncated) return;
            }
        }

        void check(Labels label) {
            auto& records = problem.states;
            int total = 0;
            for (int p=0;p<int(records.size());p++) if (records[p].initial & label) {
                const auto& u=records[p];
                incident[u.i][u.a].push_back(p);
                domain[u.i] |= bit(u.a);
                ++total;
            }
            if (total > 5000) return;
            choose(bit(problem.n)-1);
            if (truncated) return;
            if (!some) problem.surviving &= ~label;
            for (int i=0;i<int(valid.size());i++) if (!valid[i]) records[i].initial &= ~label;
        }
    };

    long prune(bool full) {
        Labels a[width][width]{};
        for (auto& s : states) {
            s.initial &= s.next & states[s.partner].next;
            a[s.i][s.a] |= s.initial;
        }
        for(int i=0;i<n;i++) {
            Labels possible = 0;
            for(int j=0;j<n;j++) possible |= a[i][j] & a[j][i];
            surviving &= possible;
        }
        for (auto& s : states)
            s.initial &= surviving & a[s.a][s.i] & a[s.b][s.j];
        balance();
        if (full && labels(surviving)<=32)
            for (int k=0;k<int(types.size());k++) if ((surviving>>k)&1) {
                Consistency job(*this, 900000);
                job.check(Labels(1)<<k);
            }
        long count = 0;
        for (auto& s : states) count += labels(s.initial &= surviving);
        for (int p : chosen) ensure((states[p].initial & wanted) == wanted);
        return count;
    }

    int witness(vector<Row> tail) {
        ensure(tail.size()==6);
        Column y[width], hi{}, lo{};
        for(int i=0;i<n;i++) y[i]=x.in[i];
        for(auto& r:tail)for(int i=0;i<n;i++) if(r[i]>i){
            int j=r[i];
            if(x.exchange(y[i],y[j],lo,hi)) {
                y[i]=lo;y[j]=hi;
            }else{r[i]=i;r[j]=j;}
        }
        for(int i=1;i<n;i++)for(int z=0;z<x.chunks;z++)ensure(!(y[i-1][z] & ~y[i][z]));
        Mask final=0,cross=0;
        for(int i=0;i<n;i++){
            if(tail[5][i]>i){ensure(tail[5][i]==i+1);final|=bit(i+1);}
            if(tail[4][i]>i)cross |= bit(tail[4][i]+1)-bit(i+1);
            int which=-1;
            for(int k=0;k<int(states.size());k++){
                auto&s=states[k];
                if(s.i==i&&s.j==tail[1][i]&&s.a==tail[0][i]&&s.b==tail[0][s.j]){
                    ensure(which<0);which=k;
                }
            }
            ensure(which>=0);chosen.push_back(which);
        }
        for(int k=0;k<int(types.size());k++)
            if(!(final&~types[k].last)&&!(cross&~(types[k].last|types[k].earlier)))
                wanted |= Labels(1)<<k;
        return labels(wanted);
    }

    bool solve(int stop) {
        long before=long(types.size())*states.size();
        std::cout<<"start "<<states.size()<<" "<<labels(wanted)<<"\n";
        for(int t=0; !stop || t<stop; t++){
            scan<true>();long reduced=prune(false);
            std::cout<<"classes "<<labels(surviving)<<" sources "<<reduced<<" checked "<<tested<<"\n";
            if(!surviving)return false;
            scan<false>();long after=prune(true);
            std::cout<<"classes "<<labels(surviving)<<" sources "<<after<<" queried "<<tested<<"\n";
            if(!surviving)return false;
            ensure(after<=before);
            if(before==after)break;
            before=after;
        }
        return true;
    }
};
}

int main(int argc, char** argv) {
    try {
        int rounds = 0;
        if (argc>1) {
            ensure(argc==3 && string(argv[1])=="--rounds");
            rounds=std::stoi(argv[2]);ensure(rounds>0);
        }
        string line;
        while (std::getline(std::cin,line)) {
            int n;
            std::istringstream input(line);
            ensure(bool(input>>n) && n>=2 && n<=width);
            vector<Row> opening, tail;
            string code;bool split=false;
            while(input>>code) {
                if(code=="|"){ensure(!split);split=true;continue;}
                (split?tail:opening).push_back(decode(code,n));
            }
            auto all=shapes(n);
            Words words(n,opening);
            std::cout<<"width "<<n<<" size "<<words.m<<" shapes "<<all.size()<<"\n";
            bool live=false;
            int traced=0;
            for(int k=0;k<int(all.size());k+=128){
                vector<Shape> slice(all.begin()+k,all.begin()+std::min(k+128,int(all.size())));
                Test job(words,slice);
                if(split)traced+=job.witness(tail);
                live|=job.solve(rounds);
            }
            ensure(!split||traced);
            std::cout<<(live?"open":"excluded")<<std::endl;
        }
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
