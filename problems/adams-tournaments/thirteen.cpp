// Order thirteen. See the accompanying coverage proof before using a partial run.
// Compile with C++17 and unsigned __int128. No precomputed input is required.
#include "extension-fragments.hpp"
#include <atomic>
#include <cassert>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>

namespace {
using namespace std;
constexpr int n=11;
constexpr unsigned bit(int j){return 1u<<j;}
inline int low(unsigned s){return __builtin_ctz(s);}
using Row=array<int,12>;
using Mat=array<Row,12>;
using H=array<unsigned,13>;
using Count=unsigned __int128;
std::string digits(Count x) {
    return (x>=10 ? digits(x/10) : "") + char('0'+x%10);
}

unsigned automorphisms(const Graph& a) {
    array<int,9> image{};
    auto visit=[&](auto&& self,int u,unsigned unused)->unsigned {
        if(!unused) return 1;
        unsigned total=0;
        for(unsigned s=unused;s;s&=s-1) {
            int v=low(s);
            if(pop(a[u])!=pop(a[v])) continue;
            bool ok=true;
            for(int j=0;j<u;++j)
                if(((a[u]>>j)^(a[v]>>image[j]))&1) {ok=false;break;}
            if(ok) {image[u]=v;total+=self(self,u+1,unused^bit(v));}
        }
        return total;
    };
    return visit(visit,0,511);
}

// Paths inside the nine-vertex parent, followed by two single-vertex insertions.
// PairTable[b][c][d][a] counts (a ... b, c ... d) disjoint, both nonempty.
// Split the first path at vertex 9. Index u,v give the predecessor and successor,
// with value 9 standing for a missing part. Interchanging the paths handles a
// split in the second path.
using Short = uint16_t;
using Ten = array<Short,10>;
using Block = array<Ten,10>;
using Pairs = array<array<Block,10>,10>;
struct Tree {
    alignas(64) Pairs term[10][10], parent, first, whole;
    Block base, nine;
    void prepare(const H& g) {
        static thread_local Block reach[512];
        unsigned into[9]{};
        for(int i=0;i<9;i++)for(unsigned h=g[i];h;h&=h-1)into[low(h)]|=bit(i);
        for(unsigned s=1;s<512;s++)for(unsigned h=s;h;h&=h-1){
            int u=low(h);
            auto& z=reach[s][u];z={};z[u]=1;
            for(unsigned b=into[u]&s;b;b&=b-1){
                auto& y=reach[s^bit(u)][low(b)];
                for(int j=0;j<9;j++)z[j]+=y[j];
            }
        }
        for(int i=0;i<9;i++)for(int j=0;j<9;j++)nine[i][j]=reach[511][j][i];
        memset(term,0,sizeof term);parent={};
        auto visit=[&](auto&&self,int c,int d,unsigned free)->void{
            auto add=[&](auto&&step,int v,int b,unsigned left)->void{
                if(v!=9)++parent[b][c][d][v];
                ++term[9][v][b][c][d][9];
                for(unsigned h=left;h;h&=h-1){
                    int u=low(h);auto& vec=term[u][v][b][c][d];
                    auto& z=reach[left][u];
                    for(int a=0;a<9;a++)vec[a]+=z[a];
                }
                if(b!=9)for(unsigned h=left&g[b];h;h&=h-1)
                    step(step,v,low(h),left^bit(low(h)));
            };
            add(add,9,9,free);
            for(unsigned h=free;h;h&=h-1)add(add,low(h),low(h),free^bit(low(h)));
            for(unsigned h=free&g[d];h;h&=h-1)
                self(self,c,low(h),free^bit(low(h)));
        };
        for(int i=0;i<9;i++)visit(visit,i,i,511^bit(i));
    }
    void make(unsigned x){
        first={};base=nine;base[9][9]=1;
        unsigned before=(511^x)|512,after=x|512;
        for(unsigned s=before;s;s&=s-1)for(unsigned w=after;w;w&=w-1){
            int u=low(s),v=low(w);
            const auto& entry=term[u][v];
            for(int b=0;b<10;b++)for(int c=0;c<10;c++)
                for(int d=0;d<10;d++)for(int a=0;a<10;a++)
                    first[b][c][d][a]+=entry[b][c][d][a];
            if(u==9&&v==9)continue;
            if(u==9){for(int d=0;d<9;d++)base[9][d]+=nine[v][d];}
            else if(v==9){for(int a=0;a<9;a++)base[a][9]+=nine[a][u];}
            else for(int a=0;a<9;a++)for(int d=0;d<9;d++)base[a][d]+=parent[u][v][d][a];
        }
        for(int b=0;b<10;b++)for(int c=0;c<10;c++)
            for(int d=0;d<10;d++)for(int a=0;a<10;a++)
                whole[b][c][d][a]=parent[b][c][d][a]+first[b][c][d][a]+first[d][a][b][c];
    }
    Mat add(unsigned y)const{
        Mat z{};z[10][10]=1;
        for(int i=0;i<10;i++)for(int j=0;j<10;j++)z[j][i]=base[i][j];
        for(unsigned s=1023^y;s;s&=s-1){
            int b=low(s);
            for(int a=0;a<10;a++)z[10][a]+=base[a][b];
            for(unsigned w=y;w;w&=w-1){
                int c=low(w);
                for(int d=0;d<10;d++)for(int a=0;a<10;a++)
                    z[d][a]+=whole[b][c][d][a];
            }
        }
        for(unsigned w=y;w;w&=w-1){
            int c=low(w);for(int d=0;d<10;d++)z[d][10]+=base[c][d];
        }
        Mat out{};
        for(int i=0;i<11;i++)for(int j=0;j<11;j++)out[i][j]=z[j][i];
        return out;
    }
};
constexpr unsigned all=2047;
struct Stats {
    uint64_t nine=0,ten=0,eleven=0,d4=0,d5=0,longer=0,bad=0;
    Count mass=0,sample=0;
};
mutex writing;

// On labels 0..10 add 12 -> 11, with respective masks X and Y.
// A shortcut is in X minus Y and a return is in Y minus X.
// Minimize the total return weight for fixed X and shortcut count.
template<int d>
void test(const H& g,const Mat& P,bool dual,Stats& stats) {
    constexpr int hi=12-d;
    unsigned empty=0,lowOnly=0,both=0,highOnly=0;
    for(int i=0;i<n;i++) {
        int k=dual?10-pop(g[i]):pop(g[i]);
        if(k<d-2 || k>hi)return;
        empty|=unsigned(k==d-2)<<i;
        lowOnly|=unsigned(k==d-1)<<i;
        both|=unsigned(k==hi)<<i;
        highOnly|=unsigned(k==hi-1)<<i;
    }
    int left=d-1-pop(both);
    if(left<=0)return; // No shortcut is possible when all of X is forced into Y.
    (d==4?stats.d4:stats.d5)++;
    Row initial{};
    Mat adjust{};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) {
        int a=dual?P[j][i]:P[i][j],b=dual?P[i][j]:P[j][i];
        initial[i]+=(both&bit(j))?b:a;
        adjust[j][i]=b-a;
    }
    auto examine=[&](unsigned X,const Row& W) {
        unsigned mustShortcut=lowOnly&X;
        if(pop(mustShortcut)>d-3)return;
        unsigned outside=all^X^empty, mustReturn=highOnly&outside, canShortcut=X^both;
        if(pop(mustReturn)>hi-2 || pop(outside)<2)return;
        int smallest=1<<28,best=0;
        for(unsigned s=outside;s;s&=s-1)smallest=min(smallest,W[low(s)]);
        for(unsigned s=canShortcut;s;s&=s-1)best=max(best,W[low(s)]);
        if(d==4 ? best<2*smallest : 2*best<3*smallest)return;
        stats.longer++;
        int required=0;
        for(unsigned s=mustReturn;s;s&=s-1)required+=W[low(s)];
        for(int j=1;j<=d-3;j++) {
            if(pop(canShortcut)<j || pop(mustShortcut)>j || pop(outside)<j+1)continue;
            if(pop(mustReturn)+(d-1-j)>hi)continue;
            unsigned ret=mustReturn,shortcut=mustShortcut;
            while(pop(ret)<j+1) {
                unsigned rem=outside^ret;
                int w=low(rem);
                for(unsigned s=rem;s;s&=s-1)if(W[low(s)]<W[w])w=low(s);
                ret|=bit(w);
            }
            while(pop(shortcut)<j) {
                unsigned rem=canShortcut^shortcut;
                int w=low(rem);
                for(unsigned s=rem;s;s&=s-1)if(W[low(s)]>W[w])w=low(s);
                shortcut|=bit(w);
            }
            int delta=-required;
            for(unsigned s=ret^mustReturn;s;s&=s-1)delta-=W[low(s)];
            for(unsigned s=shortcut;s;s&=s-1)delta+=W[low(s)];
            if(delta>=0) {
                ++stats.bad;
                unsigned Y=(X^shortcut)|ret;
                lock_guard<mutex> guard(writing);
                cerr<<"nonnegative mark d "<<d<<" delta "<<delta<<" rows";
                for(int i=0;i<11;i++) {
                    unsigned row=dual?(g[i]^all^bit(i)):g[i];
                    if(!(X&bit(i)))row|=bit(12);
                    if(!(Y&bit(i)))row|=bit(11);
                    cerr<<" "<<row;
                }
                cerr<<" "<<Y<<" "<<(X|bit(11))<<endl;
            }
        }
    };
    auto rec=[&](auto&& self,unsigned free,unsigned X,const Row& weights,int r)->void {
        if(!r){examine(X,weights);return;}
        for(unsigned s=free;s;s&=s-1) {
            int j=low(s);
            Row next{};
            for(int i=0;i<n;i++)next[i]=weights[i]+adjust[j][i];
            self(self,s&(s-1),X|bit(j),next,r-1);
        }
    };
    rec(rec,all^empty^both,both,initial,left);
}

// Retain a minimum outdegree vertex of minimum rank, including every tie.
int extend(H& g,int i,unsigned mask,int dmin,bool dual) {
    int d=pop(mask);
    if(d<dmin || d>i/2)return 0;
    int degree[11];
    unsigned tied=0;
    for(int j=0;j<i;j++) {
        g[j]=(g[j]&(bit(i)-1))|((!(mask&bit(j)))<<i);
        int v=degree[j]=pop(g[j]);
        if(v<d || v>8 || (dual && v>i-d))return 0;
        if(v==d)tied|=bit(j);
    }
    degree[i]=d;
    g[i]=mask;
    auto rank=[&](int a) {
        unsigned out=0;
        for(unsigned s=g[a];s;s&=s-1)out+=1u<<(degree[low(s)]*3);
        return out;
    };
    auto key=rank(i);
    int ties=1;
    for(unsigned s=tied;s;s&=s-1) {
        auto r=rank(low(s));
        if(r<key)return 0;
        ties+=r==key;
    }
    return ties;
}

void run(const Graph& p,Stats& stats,bool control) {
    ++stats.nine;
    H g{};
    copy_n(p.begin(),9,g.begin());
    unsigned aut=automorphisms(p);
    if(!aut || 362880%aut)abort();
    uint64_t labels=39916800/aut;
    static thread_local Tree tree;
    bool prepared=false;
    for(unsigned x=0;x<512;x++) {
        int t=extend(g,9,x,1,false);
        if(!t)continue;
        ++stats.ten;
        bool ready=false;
        for(unsigned y=0;y<1024;y++) {
            int u=extend(g,10,y,2,true);
            if(!u)continue;
            ++stats.eleven;
            bool reflect=true;
            for(int i=0;i<n;i++)if(pop(g[i])+pop(y)==10)reflect=false;
            stats.mass+=Count(labels)*(2520/t)*(27720/u)*(1+reflect);
            if(!prepared) {
                H b{};copy_n(p.begin(),9,b.begin());
                tree.prepare(b);prepared=true;
            }
            if(!ready){tree.make(x);ready=true;}
            Mat P=tree.add(y);
            if(control) {
                Rows rows{};copy_n(g.begin(),11,rows.begin());
                auto direct=pathMatrix(rows,11);
                for(int i=0;i<n;i++)for(int j=0;j<n;j++)
                    if(direct[i][j]+(i==j)!=P[i][j])abort();
            }
            stats.sample+=P[0][1];
            for(int r=0;r<=reflect;r++) {
                test<4>(g,P,r,stats);
                test<5>(g,P,r,stats);
            }
        }
    }
}
} // namespace

// Each line covers one residue class of the parent index. Sort numerically.
// Arguments: workers, first class, past-last class, modulus, direct control.
int main(int argc,char**argv) {
    int jobs=argc>1?atoi(argv[1]):1,lo=argc>2?atoi(argv[2]):0;
    int hi=argc>3?atoi(argv[3]):256,stride=argc>4?atoi(argv[4]):256;
    bool control=argc>5 && atoi(argv[5]);
    if(jobs<1||jobs>32||lo<0||hi<=lo||hi>stride||stride>191536)return 2;
    vector<Graph> parents=allBases(9,false);
    if(parents.size()!=191536)abort();
    vector<thread> pool;
    atomic<int> next{lo};
    atomic<bool> failed{false};
    for(int i=0;i<jobs;i++)pool.emplace_back([&] {
        for(;;) {
            int a=next.fetch_add(1);
            if(a>=hi)return;
            Stats s;
            for(int j=a;j<int(parents.size());j+=stride)run(parents[j],s,control);
            if(s.bad)failed=true;
            lock_guard<mutex> guard(writing);
            cout<<a<<" "<<s.nine<<" "<<s.ten<<" "<<s.eleven<<" "<<s.d4<<" "<<s.d5
                <<" "<<s.longer<<" "<<s.bad<<" "<<digits(s.sample)<<" "<<digits(s.mass)<<endl;
        }
    });
    for(auto& t:pool)t.join();
    return failed?1:0;
}
