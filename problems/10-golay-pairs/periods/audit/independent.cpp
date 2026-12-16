// Independent verification of the signed-period search at length 170.
// Build with c++ -O3 -std=c++17 independent.cpp -o independent
// No arguments performs the full run. One period argument selects a probe.
// No input file is used. Compare the output to the saved records separately.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
static constexpr int n = 170, pairs_n = 85, blocks = 17, max_k = 338;
using Tile = array<int, 5>;
using Quad = array<int, 4>;
using Triple = array<int, 3>;

void check(bool condition, const char* why) {
    if (!condition) throw runtime_error(why);
}

int dist(int a, int b, int k) {
    int x = abs(a - b);
    return min(x, k - x);
}

template<size_t M> bool distinct(const array<int, M>& a) {
    for (size_t i = 0; i < M; ++i)
        for (size_t j = 0; j < i; ++j)
            if (a[i] == a[j]) return false;
    return true;
}

// All translates with a point at 0, in either orientation.
template<size_t M> array<int, M> canonical(array<int, M> a, int k) {
    auto best = a;
    sort(best.begin(), best.end());
    for (int origin : a)
        for (int direction : {-1, 1}) {
            auto v = a;
            for (int& x : v) x = (k + direction * (x - origin)) % k;
            sort(v.begin(), v.end());
            best = min(best, v);
        }
    return best;
}

// Distances to be cancelled when adding the last point.
struct Odd {
    int count = 0;
    int elements[10]{};
    void toggle(int d, int k) {
        if (d * 2 == k) return;
        for (int i = 0; i < count; ++i)
            if (elements[i] == d) {
                elements[i] = elements[--count];
                return;
            }
        elements[count++] = d;
    }
};

template<size_t M> Odd residual(const array<int, M>& a, int k) {
    Odd parity;
    for (size_t i = 0; i < M; ++i)
        for (size_t j = 0; j < i; ++j)
            parity.toggle(dist(a[i], a[j], k), k);
    return parity;
}

// Complete an arbitrary set to a single part of even distance parities.
// If any odd label exists, one new edge must have that label.
// Otherwise the new edges either include a diameter or two equal lengths.
// In the latter case the missing site lies at a modular midpoint.
template<size_t M>
void complete(const array<int, M>& a, int k, set<array<int, M+1>>& shapes) {
    Odd previous = residual(a, k);
    if (previous.count > int(M)) return;
    auto attempt = [&](int r) {
        if (find(a.begin(), a.end(), r) != a.end()) return;
        Odd p = previous;
        for (int x : a) p.toggle(dist(x, r, k), k);
        if (p.count) return;
        array<int, M+1> result;
        copy(a.begin(), a.end(), result.begin());
        result[M] = r;
        shapes.insert(canonical(result, k));
    };
    if (previous.count) {
        int d = previous.elements[0];
        for (int x : a) {
            attempt((x + d) % k);
            attempt((x + k - d) % k);
        }
    } else if (M % 2 == 1) {
        if (k % 2 == 0)
            for (int x : a) attempt((x + k/2) % k);
    } else {
        for (int x : a)
            for (int y : a) if (x < y) {
                int s = (x+y) % k;
                for (int twice : {s, s+k})
                    if (twice % 2 == 0) attempt(twice/2);
            }
    }
}

// Enumerate the larger part by elementary distance matching. This also
// checks the two-part classification before the k=170 shortcut is applied.
struct Shapes {
    set<pair<Triple,int>> triples;
    set<Quad> fours;
    set<Tile> fives;
    explicit Shapes(int k) {
        for (int i = 1; i < k; ++i)
            for (int j = i+1; j < k; ++j) {
                Triple t{0,i,j};
                Odd p = residual(t,k);
                if (p.count == 1 || (p.count == 0 && k % 2 == 0))
                    triples.insert({canonical(t,k), p.count ? p.elements[0] : k/2});
                complete(t,k,fours);
            }

        // A single part requires the negacyclic sign and even period.
        if (k % 2) return;
        // At least eight non-diameter edges exist, hence an equal pair.
        // Place a common endpoint at zero when they intersect. Otherwise
        // orient the edges alike and put the first starting point at zero.
        for (int d = 1; 2*d < k; ++d)
            for (int x = 1; x < k; ++x) {
                Quad intersect{0,d,k-d,x};
                Quad apart{0,d,x,(x+d)%k};
                if (distinct(intersect)) complete(intersect,k,fives);
                if (distinct(apart)) complete(apart,k,fives);
            }
    }
    void verify_two_parts(int k) const {
        set<pair<Triple,int>> expected;
        set<Quad> four;
        for (int i = 1; 2*i < k; ++i)
            expected.insert({canonical(Triple{0,i,2*i},k), dist(0,2*i,k)});
        if (k % 2 == 0)
            for (int i = 1; 4*i <= k; ++i)
                four.insert(canonical(Quad{0,i,k/2,k/2+i},k));
        if (k % 7 == 0)
            four.insert(canonical(Quad{0,k/7,2*(k/7),4*(k/7)},k));
        check(expected == triples, "unmatched triple and pair shapes");
        check(four == fours, "unmatched four-site shapes");
    }
};

// Each vertex contributes a vector over F2 indexed by directed differences.
// The fixed right side is the directed distance histogram. Changing one
// colour toggles precisely the two directions on every incident edge.
// The histogram is attainable iff it lies in the span of the 17 vectors.
struct Signature {
    uint64_t word[(max_k+63)/64]{};
    void flip(int x) { word[x/64] ^= uint64_t(1) << (x%64); }
    bool get(int x) const { return (word[x/64] >> (x%64)) & 1; }
    void add(const Signature& b) {
        for (size_t i = 0; i < size(word); ++i) word[i] ^= b.word[i];
    }
    int leading() const {
        for (size_t i = 0; i < size(word); ++i)
            if (word[i]) return int(64*i) + __builtin_ctzll(word[i]);
        return -1;
    }
};

bool split_possible(const array<int,blocks>& x, int k) {
    Signature side, vertex[blocks];
    for (int i = 0; i < blocks; ++i)
        for (int j = 0; j < blocks; ++j) if (i != j) {
            int difference = x[i] - x[j];
            if (difference < 0) difference += k;
            check(difference != 0, "repeated start");
            side.flip(difference);
            vertex[i].flip(difference);
            vertex[j].flip(difference);
        }
    Signature basis[blocks];
    int pivot[blocks];
    int rank = 0;
    for (auto& column : vertex) {
        for (int i = 0; i < rank; ++i)
            if (column.get(pivot[i])) column.add(basis[i]);
        int lead = column.leading();
        if (lead < 0) continue;
        if (side.get(lead)) side.add(column);
        pivot[rank] = lead;
        basis[rank++] = column;
    }
    return side.leading() < 0;
}

struct Placement {
    Tile position, column;
};

struct Group {
    int k, family;
    long long templates = 0, starts = 0, viable = 0, visits = 0;
    long long covers = 0, passes = 0;
    void show() const {
        cout << "end " << k << ' ' << family << ' ' << templates
             << ' ' << starts << ' ' << viable << ' ' << visits
             << ' ' << covers << ' ' << passes << '\n';
    }
};

struct Search {
    // There are n anchor positions. For each, at most n-k <= 3
    // non-anchor sites admit a second representative when k < n.
    static constexpr int max_rows = 8*n;
    // For a fixed column, choose either endpoint and its site in the
    // template. Those choices determine the start residue. The whole
    // residue pattern admits at most 8 lifts.
    static constexpr int max_incident = 2*5*8;
    int k;
    Group* group{};
    Tile tile;
    Placement rows[max_rows];
    int count;
    int incidence[pairs_n][max_incident];
    int degree[pairs_n], left[pairs_n];
    bool occupied[pairs_n], disabled[max_rows];
    int trail[max_rows], trail_size;
    int chosen[blocks];

    // For each anchor r and offset t store the least representative
    // of r+t, including values exceeding n-1, which rule out that row.
    int least[max_k][n];
    explicit Search(int period) : k(period) {
        for (int t = 0; t < k; ++t)
            for (int r = 0; r < n; ++r) least[t][r] = (r+t)%k;
    }

    void collect(Tile r) {
        Tile b;
        for (int j = 0; j < 5; ++j) b[j] = min(r[j], n-1-r[j]);
        if (!distinct(b)) return;
        check(count < max_rows, "placement storage");
        rows[count++] = {r, b};
    }

    void generate() {
        count = 0;
        // The actual integer r, rather than a reduced start, anchors a row.
        for (int r = 0; r < n; ++r) {
            Tile a{r, least[tile[1]][r], least[tile[2]][r],
                      least[tile[3]][r], least[tile[4]][r]};
            if (k >= n) {
                if (*max_element(a.begin(),a.end()) < n) collect(a);
                continue;
            }
            int extra[4], num = 0;
            for (int i = 1; i < 5; ++i)
                if (a[i] + k < n) extra[num++] = i;
            for (int bits = 0; bits < (1<<num); ++bits) {
                auto b = a;
                for (int i = 0; i < num; ++i)
                    if ((bits >> i) & 1) b[extra[i]] += k;
                collect(b);
            }
        }
    }

    void terminal() {
        ++group->covers;
        array<int,blocks> x;
        for (int i = 0; i < blocks; ++i)
            x[i] = rows[chosen[i]].position[0] % k;
        if (!split_possible(x,k)) return;
        ++group->passes;
        int p = group->family == 7 ? 4 : group->family;
        string mask(n,'0');
        for (int z : chosen) {
            for (int i = 0; i < 5; ++i) {
                int a = rows[z].position[i];
                mask[i < p ? a : n-1-a] = '1';
            }
        }
        for (int i = 0; i < pairs_n; ++i)
            check(mask[i] != mask[n-1-i], "inconsistent mirror pair");
        if (mask[0]=='0')
            for (char& c : mask) c = c=='0' ? '1' : '0';
        sort(x.begin(), x.end());
        cout << "hit " << k << ' ' << p;
        for (int a : tile) cout << ' ' << a;
        for (int a : x) cout << ' ' << a;
        cout << ' ' << mask.substr(0,pairs_n) << '\n';
    }

    void take(int z) {
        for (int c : rows[z].column) {
            occupied[c] = true;
            for (int i = 0; i < degree[c]; ++i) {
                int r = incidence[c][i];
                if (disabled[r]) continue;
                disabled[r] = true;
                trail[trail_size++] = r;
                for (int b : rows[r].column) --left[b];
            }
        }
    }
    void undo(int z, int mark) {
        while (trail_size > mark) {
            int r = trail[--trail_size];
            disabled[r] = false;
            for (int b : rows[r].column) ++left[b];
        }
        for (int c : rows[z].column) occupied[c] = false;
    }

    void branch(int depth) {
        ++group->visits;
        if (depth == blocks) {
            terminal();
            return;
        }
        // Choose a least populated column, breaking ties by cyclic order
        // starting from the middle column and advancing at each level.
        int pivot = -1, best = max_incident + 1;
        int c = (pairs_n/2 + 11*depth) % pairs_n;
        for (int step = 0; step < pairs_n; ++step) {
            if (!occupied[c] && left[c] < best) {
                best = left[c];
                if (!best) return;
                pivot = c;
            }
            if (++c == pairs_n) c = 0;
        }
        check(pivot >= 0, "premature leaf");
        for (int i = 0; i < degree[pivot]; ++i) {
            int r = incidence[pivot][i];
            if (disabled[r]) continue;
            int mark = trail_size;
            chosen[depth] = r;
            take(r);
            branch(depth+1);
            undo(r,mark);
        }
    }

    void evaluate(Tile t) {
        if (!distinct(t)) return;
        if (k == 170 && (group->family == 3 || group->family == 4)
            && all_of(t.begin(),t.end(),[](int x){ return x%17 == 0; })) return;
        ++group->templates;
        tile = t;
        check(tile[0] == 0, "nonzero anchor");
        generate();
        group->starts += count;
        if (count < blocks) return;
        fill_n(degree,pairs_n,0);
        for (int r = 0; r < count; ++r)
            for (int c : rows[r].column) {
                check(degree[c] < max_incident, "incidence storage");
                incidence[c][degree[c]++] = r;
            }
        if (find(degree, degree+pairs_n, 0) != degree+pairs_n) return;
        ++group->viable;
        fill_n(occupied,pairs_n,false);
        fill_n(disabled,count,false);
        copy_n(degree,pairs_n,left);
        trail_size = 0;
        branch(0);
        check(trail_size == 0 && equal(left,left+pairs_n,degree), "incomplete undo");
    }

    void examine(const Shapes& shapes) {
        for (int family : {3,4,7,5}) {
            Group g{k,family};
            group = &g;
            if (family == 3)
                for (int j = 1; 2*j <= k; ++j)
                    for (int i = 1; 2*i < k; ++i)
                        evaluate({0,i,2*i,j,(j+2*i)%k});
            if (family == 4 && k%2 == 0)
                for (int j = 1; 2*j < k; ++j)
                    for (int i = 1; 4*i <= k; ++i)
                        evaluate({0,i,k/2,i+k/2,j});
            if (family == 7 && k%7 == 0)
                for (int j = 1; j < k; ++j)
                    evaluate({0,k/7,2*(k/7),4*(k/7),j});
            if (family == 5)
                for (auto t : shapes.fives) evaluate(t);
            g.show();
        }
        cout << flush;
    }
};

int main(int argc, char** argv) {
    int first = argc < 2 ? 167 : stoi(argv[1]);
    int last = argc < 2 ? max_k : first;
    check(argc <= 2 && first >= 167 && first <= max_k, "period outside 167..338");
    for (int k = first; k <= last; ++k) {
        Shapes shapes(k);
        shapes.verify_two_parts(k);
        Search search(k);
        search.examine(shapes);
    }
}
