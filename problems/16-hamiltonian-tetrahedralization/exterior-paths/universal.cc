// Verify the augmentation for every matching on the true triangular facets.
// Reads the oriented surface generator's output on standard input. C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif

using namespace std;
using U = uint64_t;
template<class T> int count1(T x){return __builtin_popcountll(U(x));}
template<class T> T low(T x){return x & -x;}
template<class T> int first(T x){assert(x);return count1(low(x)-1);}

using Pairing=vector<pair<int,int>>;
struct Mesh {
 int t=0;
 array<int,18> owner{};
 array<unsigned,28> adj{};
 vector<int> cells;
 Mesh(vector<int> cells,vector<int> const& marks):t(cells.size()), cells(cells){
   for(int i=0;i<t;i++){
    for(int j=0;j<i;j++)if(count1(cells[i]&cells[j])==3){
     adj[i]|=1u<<j;adj[j]|=1u<<i;
    }
   }
   for(int a=0;a<int(marks.size());++a){
    int found=-1;
    for(int i=0;i<t;++i)if((cells[i]&marks[a])==marks[a]){assert(found<0);found=i;}
    assert(found>=0);owner[a]=found;
   }
 }
};
struct Path {
    array<unsigned,28> G;
    array<int,28> solution{};
    int N;
    bool rec(int vertex,unsigned Uleft,int pos){
        solution[pos]=vertex;
        if(!Uleft)return true;
        unsigned choice=G[vertex]&Uleft;
        if(!choice)return false;
        if(!(Uleft&(Uleft-1))){solution[pos+1]=first(Uleft);return true;}
        // In the graph induced on the remaining vertices, every vertex
        // of degree one must be an end of the remaining suffix.
        unsigned leaves=0;
        for(unsigned u=Uleft;u;u-=low(u)){
            unsigned neighbors=G[first(u)]&Uleft;
            if(!neighbors)return false;
            if(!(neighbors&(neighbors-1)))leaves|=low(u);
        }
        if(count1(leaves)>=2){
            if(count1(leaves)>2)return false;
            choice&=leaves;
        }
        for(unsigned c=choice;c;c-=low(c))
            if(rec(first(c),Uleft^low(c),pos+1))return true;
        return false;
    }
    bool test(Mesh const& m,Pairing const& M){
        G=m.adj;N=m.t;
        for(auto [a,b]:M){
            int x=m.owner[a],y=m.owner[b];
            G[N]=(1u<<x)|(1u<<y);
            G[x]|=1u<<N;G[y]|=1u<<N;N++;
        }
        unsigned all=(1u<<N)-1,leaves=0;
        // An exterior vertex of degree two needs both its incidences
        // unless it is an endpoint. At most two incidences may be unused.
        int deficit=0;
        for(int i=0;i<N;i++){
            unsigned q=G[i];
            if(count1(q)==1)leaves|=1u<<i;
            if(i<m.t)deficit+=max(0,count1(q>>m.t)-2);
            else if(count1(q)==1)deficit++;
        }
        if(deficit>2 || count1(leaves)>2)return false;
        unsigned starts=leaves?low(leaves):all;
        // Test exterior starts first, then the ordinary starts.
        unsigned exterior=starts&~((1u<<m.t)-1);
        for(unsigned mask:{exterior,starts^exterior}){
            for(unsigned w=mask;w;w-=low(w))if(rec(first(w),all^low(w),0)){
                unsigned used=0;
                for(int i=0;i<N;i++){
                    int q=solution[i];used|=1u<<q;
                    if(i)assert((G[q]>>solution[i-1])&1);
                }
                assert(used==all);
                return true;
            }
        }
        return false;
    }
};


struct Audit {
    int n = 0;
    string name;
    vector<Mesh> pool;
    Pairing pairs, exception;
    Path test;
    U total = 0, failed = 0, checks = 0;

    void run(unsigned available) {
        if (!available) {
            ++total;
            for (const auto &m : pool) {
                ++checks;
                if (test.test(m, pairs)) return;
            }
            assert(n == 8 && (name == "T" || name == "O"));
            assert(!exception.empty() && pairs == exception);
            ++failed;
            return;
        }
        unsigned a = low(available);
        available ^= a;
        run(available);
        for (unsigned q = available; q; q -= low(q)) {
            pairs.emplace_back(first(a), first(q));
            run(available ^ low(q));
            pairs.pop_back();
        }
    }
};

int main() {
    const int numbers[] = {1,2,7,34,257};
    const U expected[] = {10,86,1718,54924,2416087};
    U cases = 0, failed = 0, checks = 0;
    vector<string> names;
    for (int n = 4; n <= 8; ++n) {
        U group = 0;
        for (int i = 0; i < numbers[n-4]; ++i) {
            Audit job;
            int index, k, q;
            cin >> job.n >> index >> k >> q >> job.name;
            assert(cin && n == job.n && i == index && q > 0 && k >= 0 && k <= 12);
            vector<int> marks(k);
            for (int &f : marks) {
                cin >> f;
                assert(cin && count1(f) == 3);
            }
            if (job.name != "-") {
                names.push_back(job.name);
                assert(n == 8 && k == 12);
                for (int a = 0; a < 6; ++a) {
                    int u, v;
                    cin >> u >> v;
                    assert(cin && 0 <= u && u < v && v < k);
                    job.exception.emplace_back(u, v);
                }
            }
            for (int j = 0; j < q; ++j) {
                int h;
                cin >> h;
                assert(cin && h >= 1 && h <= k+12 && h+k/2 <= 28);
                vector<int> m(h);
                for (int &c : m) {
                    cin >> c;
                    assert(cin && count1(c) == 4 && 0 < c && c < (1<<n));
                }
                job.pool.emplace_back(m, marks);
            }
            job.run((1u<<k)-1);
            assert(job.failed == unsigned(!job.exception.empty()));
            failed += job.failed;
            group += job.total;
            checks += job.checks;
        }
        assert(group == expected[n-4]);
        cases += group;
        cout << n << " vertices, " << group << " marked boundaries\n";
    }
    string extra;
    assert(!(cin >> extra) && cin.eof());
    sort(names.begin(), names.end());
    assert((names == vector<string>{"O", "T"}));
    assert(cases == 2472825 && failed == 2);
    cout << cases << " matchings, " << checks << " path tests, "
         << failed << " cases for the two geometric criteria.\n";
}
