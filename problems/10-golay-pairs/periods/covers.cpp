// Mirrored coverings at length 170. C++17 with 128-bit unsigned integers.
// Each start is a lifted copy of five residues, occupying five distinct
// mirror pairs. A leaf gives a candidate only if the seventeen starts can
// be split between two rows with the required cyclic correlations mod 2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>

namespace {
using std::array;
using std::cout;
using std::min;
using std::runtime_error;
using Word = __uint128_t;
using Count = std::uint64_t;
using Tile = array<int,5>;
constexpr int n = 170, half = n/2, size = 17, capacity = 256;
constexpr Word bit(int i) { return Word(1) << i; }
constexpr Word full = bit(half)-1;

int first(Word x) {
    return Count(x) ? __builtin_ctzll(Count(x)) : 64+__builtin_ctzll(x>>64);
}

// A set of candidate starts. Indices are increasing in the residue and
// then in the choice of representatives for the ambiguous positions.
struct Choices {
    Word a = 0, b = 0;
    Choices operator&(Choices r) const { return {a&r.a,b&r.b}; }
    Choices operator|(Choices r) const { return {a|r.a,b|r.b}; }
    Choices operator-(Choices r) const { return {a&~r.a,b&~r.b}; }
    explicit operator bool() const { return (a|b)!=0; }
    int count() const {
        return __builtin_popcountll(Count(a))+__builtin_popcountll(a>>64)
            +__builtin_popcountll(Count(b))+__builtin_popcountll(b>>64);
    }
    void add(int x) {
        if (x<128) a |= bit(x);
        else b |= bit(x-128);
    }
    int pop() {
        bool upper = !a;
        Word& value = upper ? b : a;
        int i = first(value);
        value &= value-1;
        return i+(upper ? 128 : 0);
    }
};

struct Search {
    int period, h, left;
    Tile tile;
    array<Choices,half> containing;
    array<Choices,capacity> conflict;
    array<Word,capacity> cover, mask;
    array<int,capacity> start;
    array<int,size> path;
    Count templates, starts, roots, nodes, leaves, passed;

    // Same-row incidence is 1 + x_i + x_j. One coefficient for each
    // undirected distance suffices. A diameter contributes twice.
    bool possible_split() const {
        unsigned rows[n] = {}, pivot[size] = {};
        for (int i=0;i<size;i++) for (int j=0;j<i;j++) {
            int d = std::abs(path[i]-path[j]);
            if (!d) throw runtime_error("repeated start");
            if (2*d==period) continue;
            d = min(d,period-d);
            rows[d] ^= (1u<<i)|(1u<<j)|(1u<<size);
        }
        for (int i=1;i<n;i++) {
            unsigned x = rows[i];
            while (x) {
                int u = __builtin_ctz(x);
                if (u==size) return false;
                if (!pivot[u]) { pivot[u]=x; break; }
                x ^= pivot[u];
            }
        }
        return true;
    }

    void visit(Word pending, Word s, Choices ready, int depth) {
        ++nodes;
        if (!pending) {
            if (depth!=size) throw runtime_error("incomplete cover");
            ++leaves;
            if (!possible_split()) return;
            ++passed;
            if (!(s&1)) s ^= full;
            cout << "hit " << period << ' ' << left;
            for (int p : tile) cout << ' ' << p;
            for (int p : path) cout << ' ' << p;
            cout << ' ';
            for (int j=0;j<half;j++) cout << int((s>>j)&1);
            cout << '\n';
            return;
        }
        if (!ready) return;
        if (depth>=size) throw runtime_error("depth");
        int best = capacity+1;
        Choices next;
        for (Word r=pending;r;r&=r-1) {
            Choices choices = ready&containing[first(r)];
            int count = choices.count();
            if (!count) return;
            if (count<best) {
                best=count;
                next=choices;
                if (best==1) break;
            }
        }
        while (next) {
            int p = next.pop();
            path[depth] = start[p];
            visit(pending^cover[p],s|mask[p],ready-conflict[p],depth+1);
        }
    }

    void test(int a, Tile positions) {
        // In these two families the indicated test says all five
        // positions lie in 17 Z/170. The paper excludes those tiles.
        if (period==n && a!=5 && positions[1]%17==0 && positions[4]%17==0) return;
        left=a;
        tile=positions;
        ++templates;
        Word seen = 0;
        Choices all;
        containing.fill(Choices{});
        int nr=0;
        for (int x=0;x<min(n,period);x++) {
            // The tile contains zero. For each of its five residues
            // include every lift to [0,n) independently.
            int y[5], shift[5], choices=1;
            bool valid=true;
            for (int j=0;j<5;j++) {
                int r=x+positions[j];
                if (r>=period) r-=period;
                if (r>=n) { valid=false; break; }
                y[j]=r;
                shift[j]=0;
                if (r+period<n) { shift[j]=choices; choices*=2; }
            }
            if (!valid) continue;
            for (int code=0;code<choices;code++) {
                Word w=0,s=0;
                for (int j=0;j<5;j++) {
                    int r=y[j]+((code&shift[j]) ? period : 0);
                    Word b=bit(min(r,n-1-r));
                    if (b&w) { w=0; break; }
                    w |= b;
                    if ((j<a)==(r<half)) s |= b;
                }
                if (!w) continue;
                if (nr>=capacity) throw runtime_error("too many starts");
                int p=nr++;
                start[p]=x;
                cover[p]=w;
                mask[p]=s;
                seen |= w;
                all.add(p);
                ++starts;
                for (;w;w&=w-1) containing[first(w)].add(p);
            }
        }
        if (seen!=full || nr<size) return;
        ++roots;
        for (int x=0;x<nr;x++) {
            Choices v;
            for (Word z=cover[x];z;z&=z-1) v=v|containing[first(z)];
            conflict[x]=v;
        }
        visit(full,0,all,0);
    }

    // One nonempty row. Forget the signs and keep even multiplicity
    // of every distance except a diameter. Normalize the set by
    // translation and reflection after applying the necessary patterns.
    void singles() {
        if (period&1) return;
        std::set<Tile> entries;
        auto add = [&](Tile a) {
            for (int& x:a) x=(x%period+period)%period;
            std::sort(a.begin(),a.end());
            if (std::adjacent_find(a.begin(),a.end())!=a.end()) return;
            int d[10], total=0;
            for (int i=0;i<5;i++) for (int j=0;j<i;j++) {
                int u=a[i]-a[j];
                if (2*u!=period) d[total++]=min(u,period-u);
            }
            if (total%2) return;
            std::sort(d,d+total);
            for (int i=0;i<total;i+=2) if (d[i]!=d[i+1]) return;
            Tile best=a;
            for (int eps:{1,-1}) for (int x:a) {
                Tile b=a;
                for (int& y:b) y=(eps*(y-x)+period)%period;
                std::sort(b.begin(),b.end());
                best=min(best,b);
            }
            entries.insert(best);
        };
        for (int i=1;i<h;i++) {
            add({0,i,h+i,h-i,period-i});
            for (int j=1;j<period;j++) {
                for (int p:{-2,-1,3,4}) add({0,i,2*i,p*i,j});
                add({0,i,2*i,j,j+2*i});
            }
        }
        for (const auto& t : entries) test(5,t);
    }

    void run(int k,int family) {
        period=k;
        h=k/2;
        nodes=leaves=starts=roots=templates=passed=0;
        if (family==3) {
            for (int i=1;2*i<k;i++) for (int j=1;j<=h;j++)
                if (j!=i && j!=2*i && k-j!=2*i)
                    test(3,{0,i,2*i,j,(j+2*i)%k});
        }
        if (family==4 && !(k&1)) {
            for (int i=1;2*i<=h;i++) for (int j=1;j<h;j++)
                if (j!=i) test(4,{0,i,h,h+i,j});
        }
        if (family==7 && k%7==0) {
            int u=k/7;
            for (int j=1;j<k;j++)
                if (j!=u && j!=2*u && j!=4*u) test(4,{0,u,2*u,4*u,j});
        }
        if (family==5) singles();
        cout << "end " << k << ' ' << family << ' ' << templates << ' ' << starts
             << ' ' << roots << ' ' << nodes << ' ' << leaves << ' ' << passed << '\n';
        if (!cout) throw runtime_error("output");
    }
};
}

int main(int argc,char** argv) {
    if (argc!=1 && argc!=3) return 1;
    int begin=167, end=338;
    if (argc==3) { begin=std::stoi(argv[1]); end=std::stoi(argv[2]); }
    if (begin<167 || end>338 || begin>end) return 1;
    Search z;
    for (int k=begin;k<=end;k++) for (int family:{3,4,7,5}) z.run(k,family);
    cout.flush();
    return cout ? 0 : 1;
}
