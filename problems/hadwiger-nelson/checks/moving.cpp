// Integer interval checker for the two parts of a uniform star bound.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <cstdlib>
#include <cstdint>
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr I U=1000000000000LL, A=1000000, G=80000, B=40000;
constexpr I H=U/G, L=U/B, R=280000, F=100000;
static_assert(G*H==U && L*B==U);
constexpr int NX=200, NY=240;
constexpr I caps[]={6,12,18,24,32,45,60,80,120,200,400};
void check(bool b) { if(!b) throw runtime_error("failed interval check"); }
struct Enclosure { I lo,hi; };
I w,T;
vector<I> knots[2];
void load(){
    cin>>w>>T;
    check(w==923677691688 && T==257146337891);
    for(int j=0;j<2;j++){
        int n=0; cin>>n; check(n==(j?2048:128));
        for(int i=0;i<=n;i++){
            I t=0; cin>>t; check(t>89*U/100 && t<99*U/100);
            knots[j].push_back(t);
        }
    }
    check(bool(cin));
    string extra;check(!(cin>>extra));
}
I q(I t){ // floor(sqrt(U^2-t^2))
    check(t>=0 && t<=U);
    I a=0,b=U+1;
    while(a+1<b){
        I m=(a+b)/2;
        if(Z(m)*m<=Z(U)*U-Z(t)*t)a=m;else b=m;
    }
    return a;
}
Enclosure asin_interval(I t){
    check(0<=t && t<=56*U/100);
    I x=Z(t)*t/U, s=t, v=t;
    for(int j=1;j<=21;j++){
        v=Z(v)*x*(2*j-1)*(2*j-1)/(Z(U)*2*j*(2*j+1));
        s+=v;
    }
    return {s*A/U,((s+256)*A+U-1)/U};
}
Enclosure acos_interval(I t){
    I v=q(t);
    return {asin_interval(v).lo,asin_interval(v+1).hi};
}
// r(y) for y in the first quarter. A bin must not cross a break.
int piece(I y){
    check(0<=y && y<=U/4);
    if(y<=T-U/4)return 0;
    if(y<=U/8)return 1;
    if(y<=U/2-T)return 2;
    return 3;
}
Enclosure wall(I y,int p){
    I t=min(y+U/4,U/2-y);
    int j=(p==1 || p==2);
    I a=j?T:U/4, b=j?3*U/8:T;
    const auto& k=knots[j];
    I n=k.size()-1;
    check(t>=a && t<=b && (b-a)*15000<=U*n);
    I u=(t-a)*n, m=min(n-1,u/(b-a)), r=u-m*(b-a);
    I v=(Z(k[m])*(b-a-r)+Z(k[m+1])*r)/(b-a);
    if(p<2)v=2*w-v;
    return {v-10000,v+10000};
}
struct Curve {
    I budget,mass=0,boxes=0,peak=0,at=0;
    vector<I> change;
    Curve(I p):budget(p),change(R+1,0){}
    void add(I a,I b,I c,I d){
        mass+=b-a;
        ++boxes;
        change[abs(c-b)]++;
        change[abs(c-a)]--;
        change[abs(d-b)]--;
        change[abs(d-a)]++;
    }
    void finish(){
        I slope=0,v=0;
        for(int k=R;k>=0;k--){
            v+=slope;
            check(v>=0);
            if(v>peak)peak=v,at=k;
            slope+=change[k];
        }
        check(slope==0);
    }
};
void seam(){
    vector<Curve> curves;
    for(I p:caps)curves.emplace_back(p);
    const int first=86*B/100, last=98*B/100;
    vector<Enclosure> east(last+1),west(last+1);
    for(I i=first;i<=last;i++){
        east[i]=acos_interval(i*L);
        west[i]={acos_interval(2*(w+1)-i*L).lo,acos_interval(2*w-i*L).hi};
    }
    vector<I> used(curves.size());
    for(I j=G*6/1000;j<G/4;j++){
        I y=j*H;
        int p=piece(y);
        if(piece(y+H)!=p)continue;
        I xmax=wall(y,p).lo/L;
        check(xmax<=last && xmax-B/125>=first);
        I hl=asin_interval(U/2-y-H).lo, hh=asin_interval(U/2-y).hi,
          kl=asin_interval(U/4+y).lo, kh=asin_interval(U/4+y+H).hi;
        I small=asin_interval(U/4-y).hi;
        I big=asin_interval(U/2+min(y,U/20)).lo;
        fill(used.begin(),used.end(),0);
        for(I i=xmax-1;i>=xmax-B/125;i--){
            I al=east[i+1].lo, ah=east[i].hi,
              bl=west[i].lo, bh=west[i+1].hi;
            I a,b,c,d;
            if(ah<hl && bl>=small && bh<=kl){
                a=-hl;b=-ah;c=-kh;d=-bl;
            }else if(bl>kh && ah<=big && al>=hh){
                a=-bl;b=-kh;c=-ah;d=-hl;
            }else continue;
            check(a<b && c<d);
            if(abs(c-b)>R || abs(d-a)>R)continue;
            I area=(b-a)*(d-c);
            for(size_t k=0;k<curves.size();k++){
                I cap=curves[k].budget*216*B*(A/100000)*(A/100000)/10;
                if(used[k]+area>cap)continue;
                used[k]+=area;
                curves[k].add(a,b,c,d);
            }
        }
    }
    cout<<"\"seam\":[";
    int h=0;
    for(auto& line:curves){
        line.finish();
        cout<<(h++?",":"")<<"["<<line.budget<<","<<line.boxes<<","<<line.mass<<","<<line.peak<<","<<line.at<<"]";
    }
    cout<<"],\n"<<flush;
}
// Each of the two selected subarcs has angular density dt / q(t +/- y).
void corner(){
    vector<I> Q(56*G/100+1),counts(NX+1);
    vector<Enclosure> bounds(G/2);
    for(I i=0;i<(I)Q.size();i++)Q[i]=q(i*H);
    for(I i=G/4;i<G/2;i++){
        I y=U/2-i*H;
        int p=piece(y-H);
        if(piece(y)==p)bounds[i]={wall(y-H,p).lo,wall(y,p).hi};
    }
    // z in [0,.005] x [0,.012].
    vector<I> hist(F/10,0);
    for(I j=0;j<NY;j++){
        fill(counts.begin(),counts.end(),0);
        I h=(j+1)*(G/20000);
        for(I i=G/4;i<G/2;i++){
            auto r=bounds[i];if(!r.lo)continue;
            I m=r.lo-Q[i-h]-1, n=Q[i+h+1]-r.hi;
            if(m>0)counts[min<I>(NX,m/L)]+=Z(U)*U/(Q[i-h]+1);
            if(n>0)counts[min<I>(NX,n/L)]+=Z(U)*U/(Q[i]+1);
        }
        I rate=0;
        for(int i=NX;i>0;i--){
            rate+=counts[i];
            I f=Z(rate)*F*1000000/(Z(G)*U*6283186);
            check(0<=f && f<(I)hist.size());
            hist[f]++;
        }
    }
    cout<<"\"corner\":[";
    int h=0;
    for(I i=0;i<(I)hist.size();i++)if(hist[i])cout<<(h++?",":"")<<"["<<i<<","<<hist[i]<<"]";
    cout<<"]\n";
}
int main(){ load();cout<<"{\n";seam();corner();cout<<"}\n"; }
