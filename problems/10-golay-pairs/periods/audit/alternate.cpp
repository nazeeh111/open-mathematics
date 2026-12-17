// Independent search for the parity and regular orbit tests at 151 <= k <= 166.
// Compile with c++ -std=c++17 -O3 -Wall -Wextra alternate.cpp -o alternate
// ./alternate 151 166 [family [first_template [count]]]
//   family 0 = all, -1 = catalog only. First index is zero-based.
// ./alternate --controls
//
// Differences from the primary code:
//  * enumerate possible small rows independently by adjoining one point;
//  * derive the orbits from the 85 original pairs;
//  * debit regular terms, without counters for double or other repeated hits;
//  * resolve one entire parity equation per level, selecting an odd subset;
//  * test the split by spanning syndromes in the space of distances.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using U = uint64_t;
using M = __uint128_t;
using Tile = array<int,5>;
using Keys = array<vector<Tile>,8>;
using Canonical = array<set<Tile>,8>;
constexpr int labels = 85, maxk = 166, n = 170;
constexpr int families[] = {3,4,7,5};
inline void demand(bool ok, const char *msg) { if (!ok) throw logic_error(msg); }
inline M flag(int j) {return M(1) << j;}
inline int low(M x) {
    return U(x) ? __builtin_ctzll(U(x)) : 64+__builtin_ctzll(U(x>>64));
}
inline int high(M x) {
    return U(x>>64) ? 127-__builtin_clzll(U(x>>64)) : 63-__builtin_clzll(U(x));
}
inline int count_bits(M x) {return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
struct Rows {
    U w[3]{};
    void add(int x) {w[x/64] |= U(1) << (x%64);}
    bool empty() const {return !(w[0] | w[1] | w[2]);}
    int take() {
        const int u=w[2]?2:(w[1]?1:0);
        int t=__builtin_ctzll(w[u]);
        w[u] &= w[u]-1;
        return u*64+t;
    }
    bool operator<(const Rows& b) const {
        for (int i=2;i>=0;--i) if (w[i]!=b.w[i]) return w[i]<b.w[i];
        return false;
    }
    bool operator==(const Rows& b) const {
        return w[0]==b.w[0] && w[1]==b.w[1] && w[2]==b.w[2];
    }
    void exclude(const Rows& b){for(int i=0;i<3;i++) w[i]&=~b.w[i];}
    Rows operator&(const Rows& b) const {
        return {{w[0]&b.w[0],w[1]&b.w[1],w[2]&b.w[2]}};
    }
    int size() const {
        return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2]);
    }
};

bool distinct(Tile a) {
    sort(a.begin(),a.end());
    return adjacent_find(a.begin(),a.end()) == a.end();
}
Tile canonical(int k, int p, const Tile& tile) {
    Tile best{n};
    for(int pivot=0;pivot<p;pivot++) for(int eps : {1,-1}) {
        Tile t;
        for(int j=0;j<5;j++) t[j]=(k+eps*(tile[j]-tile[pivot]))%k;
        sort(t.begin(),t.begin()+p);
        sort(t.begin()+p,t.end());
        best=min(best,t);
    }
    return best;
}

// Anchor a member of the larger part at 0. No progression assumptions.
Canonical independent(int k) {
    Canonical groups;
    M dist[n]{};
    for(int d=1;d<k;d++) if(2*d!=k) dist[d]=flag(min(d,k-d));
    for(int a=1;a<k;++a) for(int b=a+1;b<k;++b) {
        M three=dist[a]^dist[b]^dist[b-a];
        if ((three && !(three&(three-1))) || (!three && !(k%2))) {
            int step=three?low(three):k/2;
            for(int x=1;x<k;x++) {
                Tile t{0,a,b,x,(x+step)%k};
                if(distinct(t)) groups[3].insert(canonical(k,3,t));
            }
        }
        for(int c=b+1;c<k;c++) {
            M four=three^dist[c]^dist[c-a]^dist[c-b];
            if(!four) {
                bool diameter=!(dist[a] && dist[b] && dist[c] && dist[b-a] && dist[c-a] && dist[c-b]);
                for(int x=1;x<k;++x) if(x!=a && x!=b && x!=c)
                    groups[diameter?4:7].insert(canonical(k,4,{0,a,b,c,x}));
            }
            // A lone row of norm 5 is possible only for even k (and negative sign).
            if(k%2) continue;
            auto finish=[&](int x) {
                if(x>c && (dist[x]^dist[x-a]^dist[x-b]^dist[x-c])==four)
                    groups[5].insert(canonical(k,5,{0,a,b,c,x}));
            };
            if(!four) {
                for(int x=c+1;x<k;x++) finish(x);
            } else {
                // Some new edge must realize any specified odd old distance.
                int d=low(four);
                for(int x : {0,a,b,c}) {
                    finish((x+d)%k);
                    finish((x-d+k)%k);
                }
            }
        }
    }
    return groups;
}

// Match the requested multiplicities for families 3,4,7; one-part sets are
// canonicalized. Validate every family against the independent catalog.
Keys catalog(int k) {
    Keys keys;
    Canonical direct=independent(k), given;
    auto add=[&](int f,Tile a) {
        for(int& x:a) x=(x%k+k)%k;
        if(!distinct(a)) return;
        if(f==5) {
            M check=0;
            for(int i=0;i<5;i++) for(int j=0;j<i;j++){
                int d=abs(a[i]-a[j]);
                if(2*d!=k) check^=flag(min(d,k-d));
            }
            if(check) return;
        } else keys[f].push_back(a);
        given[f].insert(canonical(k,f==7?4:f,a));
    };
    for(int i=1;i*2<k;i++) for(int j=1;2*j<=k;j++) add(3,{0,i,2*i,j,j+2*i});
    if(!(k%2)) {
        int h=k/2;
        for(int i=1;4*i<=k;i++) for(int j=1;j<h;j++) add(4,{0,i,h,h+i,j});
        for(int i=1;i<h;i++) {
            add(5,{0,i,i+h,h-i,-i});
            for(int j=1;j<k;j++) {
                add(5,{0,i,2*i,j,j+2*i});
                for(int p=-2;p<=4;p++) if(p<0 || p>2) add(5,{0,i,2*i,p*i,j});
            }
        }
    }
    if(k%7==0) for(int j=1;j<k;j++) add(7,{0,k/7,2*k/7,4*k/7,j});
    demand(direct==given,"five-site families incomplete or extraneous");
    keys[5].assign(direct[5].begin(),direct[5].end());
    cerr<<"catalog "<<k;
    for(int f: families) cerr<<" "<<direct[f].size()<<"/"<<keys[f].size();
    cerr<<'\n';
    return keys;
}

struct Search {
    int k, f, label[maxk]{}, path[18]{}, depth=0, m=17;
    M population=0, initial=0, regular=0;
    int nreg, allowed, cheapest;
    Tile tile{};
    // A matrix column for each start, and its transpose.
    M col[maxk]{};
    int mass[maxk]{};
    Rows incident[labels]{}, full{}, five{}, regular_distinct{};
    U visits=0, leaves=0, small=0, hits=0;
    set<Rows>* control=nullptr;

    Search(int period,int family):k(period),f(family) {
        // Union the original mirror pairs after reduction. Repeated labels
        // reflect two pairs with the same projected residues.
        fill(label,label+k,-1);
        int next=0;
        int multiplicity[labels]{};
        for(int j=0;j<85;++j) {
            int a=j%k, b=(169-j)%k;
            if(label[a]<0) {
                demand(label[b]<0,"bad orbit");
                label[a]=label[b]=next++;
            }
            int l=label[a];
            demand(label[b]==l,"inconsistent reflection");
            ++multiplicity[l];
            initial ^= flag(l);
            population |= flag(l);
        }
        for(int x=0;x<k;++x) {
            demand(label[x]>=0,"missing residue");
            if(multiplicity[label[x]]==1 && (169-x)%k!=x)
                regular|=flag(label[x]);
            full.add(x);
        }
        nreg=count_bits(regular);
        allowed=(170-k)/4;
        demand(nreg==k-85,"wrong regular count");
    }

    void setup(Tile t) {
        tile=t;
        fill(incident,incident+labels,Rows{});
        five=Rows{};
        regular_distinct=Rows{};
        cheapest=5;
        for(int x=0;x<k;x++) {
            M z=0;
            int r=0;
            for(int y:t) {
                M h=flag(label[(x+y)%k]);
                z^=h;
                r+=(h&regular)!=0;
            }
            col[x]=z;
            mass[x]=r;
            cheapest=min(cheapest,r);
            if(count_bits(z)==5) five.add(x);
            if(count_bits(z&regular)==r) regular_distinct.add(x);
            for(;z;z&=z-1) incident[low(z)].add(x);
        }
    }

    // Project equality of colours to distance syndromes, then solve by
    // column span in F_2^{floor((k-1)/2)}. Check a witness when possible.
    M edge(int x,int y) const {
        int d=abs(x-y);
        return 2*d==k ? 0 : flag(min(d,k-d));
    }
    void finish() {
        if(control) {
            Rows key;
            for(int i=0;i<depth;i++) key.add(path[i]);
            demand(control->insert(key).second,"duplicate branch");
            return;
        }
        ++leaves;
        if(m==15) ++small;
        demand(depth==m,"wrong solution size");
        M base=0, delta[17]{}, matrix[labels]{};
        unsigned tag[labels]{};
        for(int j=0;j<m;j++) for(int i=j+1;i<m;i++) {
            M e=edge(path[i],path[j]);
            base^=e;
            delta[i]^=e;
            delta[j]^=e;
        }
        for(int j=0;j<m;j++) {
            M b=delta[j];
            unsigned q=1u<<j;
            while(b) {
                int p=high(b);
                if(!matrix[p]) {matrix[p]=b;tag[p]=q;break;}
                b^=matrix[p];
                q^=tag[p];
            }
        }
        for(int x=(m==17?-1:0);x<(m==17?0:k);++x) {
            M rhs=base;
            if(x>=0) {
                if(find(path,path+m,x)!=path+m) continue;
                for(int i=0;i<m;i++) rhs^=edge(path[i],x);
            }
            unsigned colours=0;
            while(rhs && matrix[high(rhs)]) {
                int p=high(rhs);
                rhs^=matrix[p];
                colours^=tag[p];
            }
            if(rhs) continue;
            M check=0;
            int regular_mass=0;
            for(int i=0;i<m;i++) {
                regular_mass+=mass[path[i]];
                for(int j=0;j<i;j++) if(!(((colours>>i)^(colours>>j))&1))
                    check^=edge(path[i],path[j]);
                if(x>=0) check^=edge(path[i],x);
            }
            demand(!check,"invalid colour witness");
            if(x>=0) regular_mass+=2*mass[x];
            if(regular_mass>nreg+2*allowed)
                cerr<<"overbudget record "<<k<<" "<<f<<" "<<x<<"\n";
            ++hits;
            cout<<"hit "<<k<<" "<<(f==7?4:f);
            for(int a: tile) cout<<" "<<a;
            vector<int> set_of_starts(path,path+m);
            sort(set_of_starts.begin(),set_of_starts.end());
            for(int y:set_of_starts) cout<<" "<<y;
            cout<<" "<<x<<'\n';
        }
    }

    // For a pivot with parity 1, choose exactly an odd subset of all
    // incident rows, excluding the rest permanently. A pair of extra
    // incidences always spends two units of slack.
    void visit(M residual,Rows available,int remaining,int allowance);
    void subsets(M residual,const Rows& outside,Rows choices,int remaining,
                 int allowance,bool odd,bool reg) {
        while(!choices.empty()) {
            int x=choices.take();
            M next=residual^col[x];
            int nr=remaining-1;
            int extra=nr*5-count_bits(next);
            if(extra<0) continue;
            int cap=allowance-mass[x];
            int free=cap-count_bits(next&regular);
            if(free<0) continue;
            path[depth++]=x;
            if(odd) visit(next,outside,nr,cap);
            // After an odd selection the pivot needs an even number more.
            // After an even selection it still needs an odd number.
            if(!choices.empty() && nr>0 &&
               (!odd || (nr>=2 && extra>=2 && (!reg || free>=2))))
                subsets(next,outside,choices,nr,cap,!odd,reg);
            --depth;
        }
    }
    void enumerate() {
        m=17;
        visit(initial,full,m,nreg+2*allowed);
        m=15;
        if(count_bits(initial)<=5*m && cheapest<=allowed)
            visit(initial,full,m,nreg+2*(allowed-cheapest));
    }
};

void Search::visit(M residual,Rows available,int remaining,int allowance) {
    ++visits;
    if(!remaining) {
        if(!residual) finish();
        return;
    }
    if(available.size()<remaining) return;
    if(!residual) {
        // Solve the two-row zero syndrome by joining identical columns.
        demand(remaining==2,"unexpected positive zero-syndrome width");
        while(!available.empty()) {
            int x=available.take();
            Rows other=available&incident[low(col[x])];
            while(!other.empty()) {
                int y=other.take();
                if(col[x]==col[y] && mass[x]+mass[y]<=allowance) {
                    path[depth++]=x;
                    path[depth++]=y;
                    finish();
                    depth-=2;
                }
            }
        }
        return;
    }
    const bool perfect = count_bits(residual)==remaining*5;
    const bool tight = allowance==count_bits(residual&regular);
    if(tight && !perfect) available=available&regular_distinct;
    Rows easy=available&five;
    for(M z=population^residual;z;z&=z-1) {
        int a=low(z);
        easy.exclude(incident[a]);
        if(tight && !perfect && (flag(a)&regular)) available.exclude(incident[a]);
    }
    if(perfect) available=easy;
    // A small number of clean choices is a heuristic only. No row with a
    // nonzero defect is thereby removed unless the allowance is exhausted.
    int score=11,pivot=-1;
    for(M z=residual;z;z&=z-1) {
        int a=low(z);
        int c=(incident[a]&easy).size();
        if(c<score) {pivot=a;score=c;if(!c) break;}
    }
    demand(pivot>=0,"pivot missing");
    Rows choices=available&incident[pivot];
    available.exclude(choices);
    subsets(residual,available,choices,remaining,allowance,true,(flag(pivot)&regular)!=0);
}

void controls() {
    mt19937 generator(3517);
    int cases=0,nsolutions=0,zero=0,exact=0;
    for(int k=151;k<=166;k++) {
        Search s(k,3);
        for(int test=0;test<48;++test) {
            int j=k/2;
            s.setup(test%2?Tile{0,1,2,j,j+2}:Tile{0,5,10,2,12});
            vector<int> v{0,test%2?(169-2)%k:29};
            while(v.size()<12) {
                int x=generator()%k;
                if(find(v.begin(),v.end(),x)==v.end()) v.push_back(x);
            }
            Rows available;
            for(int x:v) available.add(x);
            int take=test%2?2:3+int(generator()%2);
            M residual=0;
            int cap=0;
            for(int i=0;i<take;i++) {
                residual^=s.col[v[i]];cap+=s.mass[v[i]];
            }
            if(5*take-count_bits(residual)>18) continue;
            if(test%4==0 && cap>0) --cap;
            if(!residual) ++zero;
            if(count_bits(residual)==5*take) ++exact;
            set<Rows> expected,actual;
            for(unsigned mask=0;mask<(1u<<v.size());mask++) {
                if(__builtin_popcount(mask)!=take) continue;
                Rows a;
                int used=0;
                M check=0;
                for(unsigned z=mask;z;z&=z-1) {
                    int x=v[__builtin_ctz(z)];
                    a.add(x);
                    check^=s.col[x];
                    used+=s.mass[x];
                }
                if(used<=cap && residual==check) expected.insert(a);
            }
            s.control=&actual;
            if(cap>=count_bits(residual&s.regular)) s.visit(residual,available,take,cap);
            demand(expected==actual,"subset search control mismatch");
            ++cases;
            nsolutions+=int(actual.size());
        }
    }
    cerr<<"controls "<<cases<<" solutions "<<nsolutions<<" zero "<<zero<<" exact "<<exact<<'\n';
    demand(zero && exact && nsolutions,"controls empty");
}

int main(int argc,char** argv) {
    if(argc==2 && string(argv[1])=="--controls") { controls();return 0; }
    if(argc<3 || argc>6) {
        cerr<<"usage: alternate KLO KHI [FAMILY [FIRST [COUNT]]]\n";return 2;
    }
    int lo=stoi(argv[1]),hi=stoi(argv[2]),only=argc>3?stoi(argv[3]):0;
    int first=argc>4?stoi(argv[4]):0, limit=argc>5?stoi(argv[5]):10000;
    demand(lo>=151 && hi<=166 && lo<=hi && first>=0 && limit>0,"interval");
    demand(only==-1 || only==0 || only==3 || only==4 || only==5 || only==7,"family");
    clock_t begin=clock();
    for(int k=hi;k>=lo;k--) {
        auto keys=catalog(k);
        for(int f:families) if(only==0 || only==f) {
            Search s(k,f);
            int templates=0;
            for(int j=first;j<int(keys[f].size()) && templates<limit;j++) {
                s.setup(keys[f][j]);s.enumerate();++templates;
            }
            cout<<"end "<<k<<" "<<f<<" "<<templates<<" "<<k*templates<<" "
                <<s.small<<" "<<s.visits<<" "<<s.leaves<<" "<<s.hits<<'\n'<<flush;
            cerr<<"cpu "<<double(clock()-begin)/CLOCKS_PER_SEC<<" k "<<k<<" f "<<f<<'\n';
        }
    }
}
