// All orders and point labels in the proof are fixed. Arguments are workers,
// stride (1 for a full run) and a switch for slow checks on the sampled bases.
#include "extension-fragments.hpp"
#include <atomic>
#include <cstdlib>
#include <iostream>
#include <optional>
#include <string>
#include <thread>

namespace {
using std::array;
using Count = unsigned __int128;
using Vector = array<int,10>;
constexpr unsigned bit(int v) { return 1u<<v; }
constexpr unsigned all = bit(10)-1;
inline int first(unsigned s) { return __builtin_ctz(s); }
constexpr int denominator=2520; // multiple of 1,...,10

std::string digits(Count x) {
    return (x>=10 ? digits(x/10) : "") + char('0'+x%10);
}

unsigned automorphisms(const Graph& a) {
    array<int,9> image{};
    auto visit=[&](auto&& self,int u,unsigned unused)->unsigned {
        if(!unused) return 1;
        unsigned total=0;
        for(unsigned s=unused;s;s&=s-1) {
            int v=first(s);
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

using Witness = array<unsigned,12>;
struct Bin {
    std::uint64_t tests=0;
    Count mass=0;
    int peak=-1000000000;
    Witness rows{};
    void record(int value,const Witness& w) {
        if(value>peak || (value==peak && w<rows)) {peak=value;rows=w;}
    }
    void combine(const Bin& b) {
        tests+=b.tests;mass+=b.mass;
        if(b.tests) record(b.peak,b.rows);
    }
};
using Bins = array<array<array<Bin,8>,5>,6>;
struct Stats {
    std::uint64_t bases=0;
    Count mass=0;
    Bins bins{};
};

// Return the indicated number of heaviest indices from a mask.
unsigned take(unsigned mask,int count,const Vector& weights) {
    unsigned taken=0;
    for(int t=0;t<count;++t) {
        int winner=first(mask);
        for(unsigned s=mask&(mask-1);s;s&=s-1)
            if(weights[first(s)]>weights[winner]) winner=first(s);
        mask^=bit(winner);taken|=bit(winner);
    }
    return taken;
}
constexpr auto binomial=[] {
    array<array<int,11>,11> c{};
    c[0][0]=1;
    for(int i=1;i<=10;++i) {
        c[i][0]=1;
        for(int j=1;j<=i;++j)c[i][j]=c[i-1][j-1]+c[i-1][j];
    }
    return c;
}();

// H has vertices 0,...,9. Add x=11 and y=10 with x -> y.
// X and Y below omit the two new vertices. We require |X|=d-1,
// |Y|=k, |X & Y|=r, and every outdegree to be in [d,11-d].
void optimize(const Rows& H,const Paths& P,Stats& out,int d,std::uint64_t mass,bool verify) {
    int hi=11-d;
    unsigned both=0,neither=0,notBoth=0,atLeastOne=0;
    for(int i=0;i<10;++i) {
        int degree=pop(H[i]);
        if(degree<d-2 || degree>hi) return;
        if(degree<d) notBoth|=bit(i);
        if(degree==d-2) neither|=bit(i);
        if(degree>hi-2) atLeastOne|=bit(i);
        if(degree==hi) both|=bit(i);
    }
    Vector row{};
    array<Vector,10> skew{};
    for(int i=0;i<10;++i) {
        row[i]=1; // the singleton
        for(int j=0;j<10;++j) {
            row[i]+=P[i][j];skew[i][j]=P[i][j]-P[j][i];
        }
    }
    unsigned free=all^(neither|both);
    for(unsigned subset=free;;subset=(subset-1)&free) {
        unsigned Y=subset|both;
        int k=pop(Y);
        if(k>=d && k<=hi) {
            unsigned forced=atLeastOne&~Y;
            unsigned inside=Y&~notBoth&~both;
            unsigned outside=all&~Y&~neither&~forced;
            Vector weights=row;
            int offset=0;
            for(unsigned s=Y;s;s&=s-1) {
                int j=first(s);offset-=row[j];
                for(int i=0;i<10;++i) weights[i]+=skew[j][i];
            }
            for(int r=2;r<=d-1;++r) {
                int a=r-pop(both),b=d-1-r-pop(forced);
                if(a<0 || b<0 || a>pop(inside) || b>pop(outside))continue;
                unsigned X=both|forced|take(inside,a,weights)|take(outside,b,weights);
                int delta=offset;
                for(unsigned s=X;s;s&=s-1)delta+=weights[first(s)];
                auto& bin=out.bins[d][r][k];
                ++bin.tests;
                auto choices=binomial[pop(inside)][a]*binomial[pop(outside)][b];
                bin.mass+=Count(mass)*choices;
                if(verify) {
                    // Enumerate X directly and compare the two endpoint sums.
                    int best=-1000000000,count=0;
                    for(unsigned mask=0;mask<=all;++mask) {
                        if(pop(mask)!=d-1 || pop(mask&Y)!=r)continue;
                        bool ok=true;
                        for(int i=0;i<10;++i) {
                            int v=pop(H[i])+!(mask&bit(i))+!(Y&bit(i));
                            if(v<d || v>hi) {ok=false;break;}
                        }
                        if(!ok)continue;
                        ++count;
                        int value=0;
                        for(int i=0;i<10;++i)for(int j=0;j<10;++j) {
                            int paths=P[i][j]+(i==j);
                            if((mask&bit(i)) && !(Y&bit(j))) value+=paths;
                            if((Y&bit(i)) && !(mask&bit(j))) value-=paths;
                        }
                        best=std::max(best,value);
                    }
                    if(best!=delta || choices!=count)std::abort();
                }
                if(delta>=bin.peak) {
                    Witness w{};
                    for(int i=0;i<10;++i)
                        w[i]=H[i]|((Y&bit(i))?0:bit(10))|((X&bit(i))?0:bit(11));
                    w[10]=Y;w[11]=X|bit(10);
                    bin.record(delta,w);
                }
            }
        }
        if(!subset)break;
    }
}

void extend(const Graph& parent,Stats& out,bool verify) {
    auto aut=automorphisms(parent);
    if(!aut || 362880%aut) std::abort();
    std::uint64_t labels=10*(362880/aut);
    std::optional<Fragments> fr;
    for(unsigned mask=0;mask<512;++mask) {
        int low=pop(mask);
        if(low<2 || low>4)continue;
        Rows H{};H[9]=mask;
        Vector degrees{};degrees[9]=low;
        bool ok=true;
        for(int i=0;i<9;++i) {
            H[i]=parent[i]|((mask&bit(i))?0:bit(9));
            degrees[i]=pop(H[i]);
            if(degrees[i]<low || degrees[i]>7) {ok=false;break;}
        }
        if(!ok)continue;
        // Among vertices of minimum outdegree, minimize an invariant of
        // the multiset of out-neighbor degrees. Retain every tie.
        auto rank=[&](int i){
            int code=0;
            for(unsigned s=H[i];s;s&=s-1)code+=1<<(3*degrees[first(s)]);
            return code;
        };
        int key=rank(9),ties=1;
        for(int i=0;i<9;++i)if(degrees[i]==low) {
            auto value=rank(i);
            if(value<key) {ok=false;break;}
            if(value==key)++ties;
        }
        if(!ok)continue;
        if(!fr)fr.emplace(parent,9);
        auto P=fr->add(mask);
        if(verify && pathMatrix(H,10)!=P)std::abort();
        auto mass=labels*(denominator/ties);
        ++out.bases;out.mass+=mass;
        optimize(H,P,out,4,mass,verify);
        optimize(H,P,out,5,mass,verify);
    }
}
} // namespace

int main(int argc,char** argv) {
    unsigned workers=argc>1?std::atoi(argv[1]):1;
    int stride=argc>2?std::atoi(argv[2]):1;
    bool verify=argc>3 && std::atoi(argv[3]);
    if(workers<1 || workers>32 || stride<1 || stride>191536)return 2;
    auto parents=allBases(9,false);
    if(parents.size()!=191536)return 1;
    std::cout<<"order 12 parents "<<parents.size()<<" stride "<<stride<<std::endl;
    std::vector<Stats> results(workers);
    std::atomic<unsigned> cursor{0};
    std::vector<std::thread> pool;
    for(unsigned w=0;w<workers;++w)pool.emplace_back([&,w]{
        for(;;) {
            unsigned index=cursor.fetch_add(stride);
            if(index>=parents.size())break;
            if(stride==1 && index%8192==0)std::cerr<<"assigned "<<index<<std::endl;
            extend(parents[index],results[w],verify);
        }
    });
    for(auto& worker:pool)worker.join();
    Count mass=0;
    std::uint64_t bases=0;
    for(auto& s:results) {mass+=s.mass;bases+=s.bases;}
    std::cout<<"bases "<<bases<<" scaled_mass "<<digits(mass)<<" denominator "<<denominator<<"\n";
    bool success=true;
    for(int d:{4,5})for(int r=2;r<d;++r)for(int k=d;k<=11-d;++k) {
        Bin sum;
        for(const auto& s:results)sum.combine(s.bins[d][r][k]);
        if(!sum.tests || sum.peak>=0)success=false;
        std::cout<<"d "<<d<<" r "<<r<<" k "<<k<<" checks "<<sum.tests
                 <<" scaled_mass "<<digits(sum.mass)<<" peak "<<sum.peak<<" rows";
        for(unsigned row:sum.rows)std::cout<<" "<<row;
        std::cout<<"\n";
    }
    return success?0:1;
}
