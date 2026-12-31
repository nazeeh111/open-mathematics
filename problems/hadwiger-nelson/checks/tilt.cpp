// Optimise the two conditional thresholds at each height by exact quadrature.
// Use the left-hand data only from O'Neill et al., §9, in units of 10^(-12).
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
#include <stdexcept>
#include <string>
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr I U=1000000000000LL,W=923111560246LL;
constexpr I left_hole[]={3673765364,3465107313,3256662786,3047757021,2838089895,2618266220,
2383876640,2150249605,1916357203,1681629236,1446502958,1211236622,975983025,
741894261,509856145,302302446,25666952,0};
constexpr I N=50000, J=N/8, T=N*8/100, STEP=5;
static_assert(N%8==0 && J%STEP==0 && U%N==0);
constexpr I dT=U/N;
constexpr I interp=3000, weight=200000000;
constexpr int levels=26;
string write_integer(Z a){
    if(a<0)throw logic_error("negative");
    if(a<10)return string(1,char('0'+int(a)));
    return write_integer(a/10)+char('0'+int(a%10));
}
void check(bool b){
    if(!b)throw logic_error("range");
}
I qfloor(I t){
    I a=0,b=U+1;
    while(b>a+1){
        I m=(a+b)/2;
        if(Z(m)*m<=Z(U)*U-Z(t)*t)a=m;else b=m;
    }
    return a;
}
I hole(I j){
    constexpr I count=540000000/dT;
    static_assert(count*dT==540000000);
    I k=j/count,r=j%count;
    if(k>=17)return 0;
    return (left_hole[k]*(count-r)+left_hole[k+1]*r)/count;
}
// cost term [s*(r-t)]_+ (a + z*b), z = -1/4,...,1/4.
struct Event{I t,a,b;int s;};
struct Line{
    I DA=0, DB=0; Z A=0,B=0;
    void add(const Event &e, I sign){
        DA+=sign*e.a; DB+=sign*e.b;
        A-=Z(sign)*e.a*e.t; B-=Z(sign)*e.b*e.t;
    }
};
int main(){
    vector<I> Q(29*N/50+1), R(Q.size());
    for(I k=0;k<(I)Q.size();++k){
        Q[k]=qfloor(k*dT);
        R[k]=(Z(U)*U+Q[k]-1)/Q[k]+weight;
    }
    vector<Z> sum(levels*2-1,0);
    I yrows=0;
    for(int y=0;y<=J;y+=STEP){
        int u=N/2-y,v=N/4+y,l=N/4-y;
        I rho=(Q[u]+2*W-Q[v])/2;
        I lower=max(867*U/1000,rho-8*U/1000),upper=min(979*U/1000,rho+8*U/1000);
        check(lower<upper && 2*W-lower<98*U/100 && 2*W-upper>8661*U/10000);
        vector<Event> events;Line line;
        // Tail t >= .08 has the same sign as the last endpoint and is empty.
        for(int j=0;j<=T;j++){
            I h=hole(j),wt=(j==0||j==T)?1:2;
            auto take=[&](int k,int s,int orientation, I base, int qsign){
                I t=base+s*h+qsign*Q[k]-s*(interp+2);
                Event e{t,R[k]*wt,orientation*U*wt,s};
                if((s==1 && t>=upper)||(s==-1 && t<=lower))return;
                check(j<T);
                if(t<=lower)line.add(e,1);
                else if(t<upper)events.push_back(e);
                if(s==-1)line.add(e,-1);
            };
            // Same column: left and up (A), right and down or right and up (B).
            take(u-j,1,-1,0,1);
            take(v-j,-1,1,2*W,-1);
            take(l-j,-1,1,2*W,-1);
            // Next columns: right and down (A), left and up (B).
            take(v+j,1,1,2*W,-1);
            take(u+j,-1,-1,0,1);
        }
        sort(events.begin(),events.end(),[](const auto& a,const auto& b){return a.t<b.t;});
        vector<Z> best(levels*2-1,Z(1)<<110);
        auto consider=[&](I r){
            Z a=100*(line.A+Z(r)*line.DA),b=line.B+Z(r)*line.DB;
            for(int i=1-levels;i<levels;i++){
                int k=levels-1+i;
                best[k]=min(best[k],a+i*b);
            }
        };
        consider(lower);
        for(const auto& e:events){consider(e.t);line.add(e,1);}
        consider(upper);
        for(int i=0;i<2*levels-1;i++){
            check(best[i]>=0);
            sum[i]+=best[i]*((y==0||y==J)?1:2);
        }
        ++yrows;
    }
    // Divide by 100 U^2 (for angular integrand and tilt), 4 N^2/STEP
    // (for the two unnormalized trapezoid sums). Python handles the rest.
    cout<<"{\"levels\":"<<levels<<",\"rows\":"<<yrows<<",\"denominator\":"
        <<write_integer(Z(400)*U*U*N*(N/STEP))<<",\"integrals\":[";
    for(int i=0;i<levels;i++){
        if(i)cout<<",";
        cout<<write_integer(sum[levels-1-i]+sum[levels-1+i]);
    }
    cout<<"]}\n";
}
