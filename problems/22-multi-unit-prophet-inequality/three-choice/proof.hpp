// Integer checker for a known i.i.d. three-selection problem.
// All numerical construction is in search.cpp. No assertions can be disabled.
#pragma once
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>
namespace adjacent {
using std::vector;
using std::uint64_t;
using U = unsigned __int128;
static_assert(sizeof(U)==16 && sizeof(uint64_t)==8);
inline void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}
inline std::string decimal(U x) {
    std::string s;
    do { s.push_back(char('0'+x%10)); x/=10; } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}
// Inputs represent multiples of 2^-61. All intermediate fixed-point
// quantities are multiples of 2^-82. Returning upper bounds one unit
// higher, even when exact, simplifies the checker.
constexpr uint64_t unit=uint64_t(1)<<61;
constexpr U D=U(1)<<82;
constexpr U mask=(U(1)<<41)-1;
inline U scaled(uint64_t x) { return U(x)<<21; }
inline U mul(U x, U y) {
    const U a=x>>41, b=y>>41, c=x&mask, d=y&mask;
    return a*b+((a*d+b*c+((c*d)>>41))>>41);
}
inline U up(U x,U y) { return mul(x,y)+1; }
inline U power(U x,int m) {
    // For 0<=x<=D the exact scaled power exceeds the computed one
    // by at most m-1 ulps. Prove by composing products on [0,1].
    U r=D;
    while (m) {
        if (m&1) r=mul(r,x);
        m>>=1;
        if (m) x=mul(x,x);
    }
    return r;
}
struct Witness {
    int n;
    // Columns are indexed by increasing remaining rejections.
    // Row 1, then rows 2 and 3, each with n-3 entries.
    vector<uint64_t> cutoff;
    // Tangencies for the consecutive pieces in sorted cutoff order.
    vector<uint64_t> tangent;
    // Cumulative body probabilities, values and escape.
    vector<uint64_t> endpoint, value;
    uint64_t escape, lower;
};
struct Bounds {uint64_t lo,hi;};
inline void validate(const Witness& z) {
    require(4<=z.n && z.n<=100000,"dimension");
    auto len=std::size_t(3*(z.n-3));
    for (const auto* v : {&z.cutoff,&z.tangent,&z.endpoint,&z.value}) {
        require(v->size()==len,"length");
        for (auto u : *v) require(u<=unit,"unit interval");
    }
    require(std::is_sorted(z.endpoint.begin(),z.endpoint.end()),"order");
    require(0<z.lower && z.lower<=unit && 0<z.escape && z.escape<=unit,"scalars");
}
struct Term {uint64_t x; U w;};
inline bool less_term(const Term& a,const Term& b) {return a.x<b.x;}
inline void check_lower(const Witness& z) {
    const int n=z.n, m=n-3;
    const U r=scaled(z.lower);
    U a=D,b=0,c=0,slope=0;
    vector<Term> terms(3*m);
    for(int i=m-1;i>=0;--i){
        auto q3=z.cutoff[2*m+i], q2=z.cutoff[m+i], q1=z.cutoff[i];
        terms[2*m+i]={q3,a};
        b+=mul(a,scaled(q3));
        a=mul(a,D-scaled(q3));
        terms[m+i]={q2,b};
        c+=mul(b,scaled(q2));
        b=mul(b,D-scaled(q2));
        terms[i]={q1,c};
        c=mul(c,D-scaled(q1));
    }
    slope=3*a+2*b+c;
    for(auto p : terms) slope+=p.w;
    require(slope>=r*n,"initial slope");
    std::sort(terms.begin(),terms.end(),less_term);
    U base=0;
    for(int i=0;i<3*m;++i){
        auto term=terms[i];
        U left=scaled(term.x), right=(i+1==3*m ? D : scaled(terms[i+1].x));
        slope-=term.w;
        base+=mul(left,term.w);
        const U t=scaled(z.tangent[i]);
        U P=power(D-t,m);
        U quadratic=mul(t, (U(m)*(m+1)/2)*t);
        U lost=mul(3*D+2*m*t+quadratic,mul(D-t,P));
        require(lost<=3*D,"tail formula");
        U val=3*D-lost;
        U lo=n*mul(D+m*t+quadratic,P), hi=n*up(D+m*t+quadratic+1,P+m);
        // value upper bound, lower/upper derivative bounds. Skip
        // a nonpositive tangent. Slopes and intercepts are rounded down.
        for (U u : {left,right}) {
            U tangent;
            if (u>=t) tangent=val+up(u-t,hi);
            else {
                U sub=mul(t-u,lo);
                if (val<=sub) continue;
                tangent=val-sub;
            }
            const U needed=up(r,tangent),have=base+mul(slope,u);
            if (have<needed)
                throw std::runtime_error("tangent i="+std::to_string(i)+
                    " u="+decimal(u)+" gap=-"+decimal(needed-have));
        }
    }
}
struct Atom {uint64_t x,mass;};
inline uint64_t check_upper(const Witness& z) {
    int n=z.n,m=n-3;
    vector<Atom> atoms(3*m);
    uint64_t prev=0;
    for(int i=0;i<3*m;++i){
        atoms[i]={z.value[i],z.endpoint[i]-prev};
        prev=z.endpoint[i];
    }
    std::sort(atoms.begin(),atoms.end(),[](Atom a,Atom b){return a.x<b.x;});
    const U c=scaled(z.escape);
    U prophet=n*c;
    struct Tail {U prob,moment;};
    vector<Tail> tail(3*m+1);
    for(int i=3*m-1;i>=0;--i){
        U mass=scaled(atoms[i].mass),v=scaled(atoms[i].x);
        U t=tail[i+1].prob+mass;
        tail[i]={t,tail[i+1].moment+up(mass,v)};
        U delta=v-(i?scaled(atoms[i-1].x):0);
        U quadratic=up(t, (U(m)*(m+1)/2)*t);
        U lost=up(3*D+2*m*t+quadratic,up(D-t,power(D-t,m)+m));
        if(lost<3*D) prophet+=mul(delta,3*D-lost);
    }
    // The positive part in the Bellman call vanishes at the omitted zero.
    // Use binary search for the first atom strictly above d.
    auto gain=[&](U d) {
        int l=0,r=3*m;
        while(l<r){
            int j=(l+r)/2;
            if(scaled(atoms[j].x)>d)r=j; else l=j+1;
        }
        const auto& t=tail[l];
        U skip=mul(d,t.prob);
        require(t.moment>=skip,"call");
        return c+t.moment-skip;
    };
    U x=0,y=0,v=0;
    for(int i=0;i<n;++i){
        require(x<=v && v<=y,"prices");
        U dx=gain(x),dv=gain(v-x),dy=gain(y-v);
        x+=dx;
        v+=dv;
        y+=dy;
    }
    require(y<=prophet,"upper certificate is uninformative");
    // Return ceiling(unit*y/prophet). Avoid a wide numerator.
    uint64_t lo=0,hi=unit;
    while(lo<hi){
        uint64_t u=(lo+hi)/2;
        if(mul(scaled(u),prophet)>=y)hi=u;else lo=u+1;
    }
    return lo;
}
inline Bounds verify(const Witness& z) {
    validate(z);
    check_lower(z);
    uint64_t upper=check_upper(z);
    require(z.lower<=upper,"inconsistent bounds");
    return {z.lower,upper};
}
} // namespace adjacent
