// Signed periods 151 through 166. Require the parity of each
// mirror orbit and bound the number of excess pairs on the orbits
// with just two original positions. Each search is for a set of
// 17 starts or a set of 15 with one additional doubled start.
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
using Tile=array<int,5>;
constexpr int half=85,n=170,maximum=17,capacity=256;
constexpr Word bit(int i) { return Word(1) << i; }
int first(Word x) {
    return Count(x) ? __builtin_ctzll(Count(x)) : 64+__builtin_ctzll(x>>64);
}
inline int bits(Word x) {
  return __builtin_popcountll(Count(x))+__builtin_popcountll(Count(x>>64));
}

// Sets of starts use one bit per residue.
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
    int period, h, left, b;
    Tile tile;
    array<Choices,half> containing;
    array<Choices,capacity> conflict;
    array<Word,capacity> cover, burst;
    array<int,maximum> path;
    int size;
    Count smaller=0;
    void hit(int extra){
        ++passed;
        cout<<"hit "<<period<<' '<<left;
        for (int t:tile) cout<<' '<<t;
        for (int i=0;i<size;i++) cout<<' '<<path[i];
        cout<<' '<<extra<<'\n';
    }
    Count templates, starts, nodes, leaves, passed;
    Word target;
    // A doubled start has one term of each colour. It contributes
    // one same-colour edge to every other start at their distance.
    bool possible_split(int extra) const {
        unsigned rows[n] = {}, pivot[maximum] = {};
        for (int i=0;i<size;i++) for (int j=0;j<i;j++) {
            int d = std::abs(path[i]-path[j]);
            if (!d) throw runtime_error("repeated start");
            if (2*d==period) continue;
            d = min(d,period-d);
            rows[d] ^= (1u<<i)|(1u<<j)|(1u<<size);
        }
        if (extra>=0) for (int i=0;i<size;i++){
            int d=std::abs(path[i]-extra);
            if(!d)return false;
            if(2*d!=period) rows[min(d,period-d)]^=1u<<size;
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
    void done() {
        ++leaves;
        if(size==17){if(possible_split(-1))hit(-1);}
        else {
            ++smaller;
            for(int x=0;x<period;x++)
              if(possible_split(x))hit(x);
        }
    }
    // If every remaining term has to toggle a different odd slot,
    // only disjoint placements are possible.
    void exact(Word pend, Choices active, int d) {
        ++nodes;
        if (!pend) {if (d==size) done();return;}
        Choices choose;
        int best=period+1;
        for (Word z=pend; z; z&=z-1) {
            Choices v=active&containing[first(z)];
            int cnt=v.count();
            if (!cnt) return;
            if (cnt<best) {
                best=cnt;
                choose=v;
                if (cnt==1) break;
            }
        }
        while (choose) {
            int x=choose.pop();
            path[d]=x;
            exact(pend^cover[x],active-conflict[x],d+1);
        }
    }

    Choices simple;
    Word normal;
    // pend stores the current disagreement with the required parity.
    // flaws counts the remaining allowance for excess pairs.
    // Among the chosen column's eligible rows, try each as the
    // least one in a completion. Retain every larger eligible row.
    void search(Word pend,Choices active,int d,int flaws){
        int slack=(size-d)*5-bits(pend);
        if(slack<0) return;
        if(!slack){
            if(d==size){done();return;}
            Choices avail=active&simple;
            for(Word x=target&~pend;x;x&=x-1) avail=avail-containing[first(x)];
            exact(pend,avail,d);return;
        }
        ++nodes;
        if(!pend && size-d!=2) throw runtime_error("slack");
        Choices clean=active&simple;
        for(Word x=target&~pend;x;x&=x-1) clean=clean-containing[first(x)];
        Word m=pend;
        int best=17,pivot=0;
        for (Word z=m;z;z&=z-1){
            int t=first(z);
            int c=(clean&containing[t]).count();
            if(c<best){best=c;pivot=t;if(c==0) break;}
        }
        Choices todo=pend?(containing[pivot]&active):active;
        while(todo){
            int r=todo.pop();
            Choices unusable;unusable.add(r);active=active-unusable;
            Word z=pend^cover[r];
            int nf=flaws-bits(burst[r])-bits((cover[r]&normal)&~pend);
            if(nf<0||bits(z)>(size-1-d)*5) continue;
            path[d]=r;
            search(z,active,d+1,nf);
        }
    }

    void test(int a,Tile t){
        left=a;tile=t;
        ++templates;
        b=n-period;
        // The regular orbits have indices b through 84.
        // The other orbits have indices 0 through ceil(b/2)-1.
        normal=(bit(half)-bit(b));
        Word spec=bit((b+1)/2)-1;
        target=normal|spec;
        Word pend=normal|((b&1)?bit(b/2):0);
        containing.fill(Choices{});
        simple=Choices{};
        Choices all;
        for(int x=0;x<period;x++){
            Word u=0,v=0;
            for(int t:tile){
                int y=(t+x)%period,r=std::min(y,(169-y)%period);
                v|=u&bit(r);u^=bit(r);
            }
            cover[x]=u;
            burst[x]=v&normal;
            all.add(x);
            if(!v)simple.add(x);
            for(Word z=u;z;z&=z-1) containing[first(z)].add(x);
            ++starts;
        }
        for(int x=0;x<period;x++){
            Choices w;
            for(Word z=cover[x];z;z&=z-1) w=w|containing[first(z)];
            conflict[x]=w;
        }
        size=maximum;
        search(pend,all,0,b/4);
        if(b>=10){
            size=maximum-2;
            // A repeated start adds two terms per regular site.
            // Even before placing it, charge at least the minimum.
            int low=5;
            for(int x=0;x<period;x++)
                low=min(low,bits(cover[x]&normal)+2*bits(burst[x]));
            if(low<=b/4)search(pend,all,0,b/4-low);
        }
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
        nodes=leaves=starts=templates=passed=smaller=0;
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
             << ' ' << smaller << ' ' << nodes << ' ' << leaves << ' ' << passed << '\n';
        if (!cout) throw runtime_error("output");
    }
};
}

int main(int argc,char** argv) {
    if(argc!=1 && argc!=3)return 1;
    int lo=151,hi=166;
    if(argc==3){lo=std::stoi(argv[1]);hi=std::stoi(argv[2]);}
    if(lo<151 || hi>166 || lo>hi)return 1;
    Search z;
    for(int k=hi;k>=lo;k--) for(int f:{3,4,7,5}){
        z.run(k,f);
        cout.flush();
        if(!cout)return 1;
    }
}
