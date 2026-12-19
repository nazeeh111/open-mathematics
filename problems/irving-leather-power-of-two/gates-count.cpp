// Full cuts on sixteen couples. Run in C++17 with assertions enabled.
// The states at an antichain of four binary blocks are either
// chains in each two-unit group or concentrated on a partition.
#ifdef NDEBUG
#error Compile with assertions enabled
#endif
#include <array>
#include <cstdio>
#include <map>
#include <algorithm>

#include <cassert>

namespace {
using namespace std;
constexpr int maxN=56;
int pow2(int n){return 1<<n;}
int pairs(int m){return m*m/4;}   // product of two lengths summing to m
int T(int r,int s=4){
    assert(s<=r&&r<=2*s);
    int z=pow2(2*s-r);
    for(int j=0;j<r-s;++j)z*=3;
    return z;
}

struct Counts {
    int u,v;
    explicit Counts(int n){
        u=n*n/3;
        v=(n/3)*((n+1)/3)*((n+2)/3);
        if(n==14||n==15){
            int bound=(4*u+12*(n-12))/3;
            assert(3*((n-3)*(n-3)/4)<=bound);
            v=min(v,bound);
        }
        if(n>=16){
            u=min(u,10*n-72);
            v=min(v,(19*u+54*(n-12))/15);
        }
    }
};
int W(int n){Counts t(n);return 1+n+t.u+t.v;}
int linkBound(int n,int r,int a){
    int p=n-r,l=10-max(2,r-4),h=min(l+2,(p+min(20-r,p))/4);
    int k=r==8?4:6,cost=h*h/4+2*min(h,k);
    for(int i=k+1;i<=min(l,h);++i)
        cost=max(cost,i*(h-i)+2*i+(h-i)*(h-i)/4);
    return a*(T(r-a,3)+h+cost);
}
int outer(int n,int r){
    int z=0,p=n-r;
    for(int a:{1,2})if(3<=r-a&&r-a<=6)
        z=max(z,W(n-a)+linkBound(n,r,a));
    Counts t(p);
    return min(z,T(r)+9*p+3*t.u+t.v);
}
int e(int i){return i==3?1:2;}
int advance3(int i,int j,int s,int k){
    int q=k*k/4;
    if(k>=4)q=min(q,3*k-8);
    int between=i+j-3+min(i,j)-3+k*(e(i)+e(j));
    return (1+s)*(T(j,3)-1+k+q+between);
}
int four(int r,int t,int k){
    // Bounds on the polynomial at one for a four-block change.
    int n=r+t+k,z=0;
    for(int a:{1,2})if(3<=r-a&&r-a<=6)
        for(int b:{1,2})if(3<=t-b&&t-b<=6)
            z=max(z,W(n-a-b)+linkBound(n,r,a)+linkBound(n,t,b));
    Counts f(k);
    return min(z,T(r)+T(t)-1+4*(r+t+min(r,t))+25*k+5*f.u+f.v);
}

// An upper bound on the mixed term of two chain vectors of masses
// at most p,q. Use three complementary pairs independently.
using Table=array<array<int,17>,17>;
Table cross[9]{};
bool valid(int i,int r){return 2<=i&&i<=4&&2<=r-i&&r-i<=4;}
void makeCross(){
    for(int r=4;r<=8;++r){
        Table z{};
        for(int j=0;j<3;++j){
            Table w{};
            // Give the lengths 2 to the first r-4 blocks. Each
            // partition is determined by the partner j+1 of block 0.
            int i=2+(r>4)+(r>5+j);
            int b=r-i;
            assert(valid(i,r));
            for(int a=0;a<=10-i;++a)for(int c=0;c<=10-b;++c)
            for(int u=0;u<=min(10-i,12-i-a);++u)
            for(int v=0;v<=min(10-b,12-b-c);++v)
            for(int p=a+c;p<=16;++p)for(int q=u+v;q<=16;++q)
                w[p][q]=max(w[p][q],z[p-a-c][q-u-v]+a*v+c*u);
            z=w;
        }
        cross[r]=z;
    }
}

// On one side of a partition, m is the number of gates in its two
// boundary blocks, n the length including the group, z the number
// of antichains supported there, with the empty antichain included.
struct Side {
    int m,n,z;
    Side(int i,int g=0):m(i),n(i+g),z(T(i,2)+g){}
    Side(int i,int j,int v):m(i),n(j),z(v){}
};
using Key=array<int,6>;
struct Layer{
    // chain[r][p] bounds prefixes with two-unit groups that are
    // chains, allowing a total of up to p gates in these groups.
    int chain[9][17]{};
    map<Key,int> conc;
    void simple(int r,int p,int z){
        p=min(p,20-r);
        chain[r][p]=max(chain[r][p],z);
    }
    void put(Side x,Side y,int z){
        for(Side s:{x,y}){
            assert(2<=s.m&&s.m<=4&&s.m<=s.n&&s.n<=12);
            assert(T(s.m,2)<=s.z&&s.z<=1+2*s.n);
        }
        Key a={x.m,x.n,x.z,y.m,y.n,y.z};
        int& u=conc[a];u=max(u,z);
    }
};
Layer dp[57][2];
int ans[57][2]{};
void update(int& x,int y){x=max(x,y);}

// Allocate at most p gates on the opposite side to two groups with
// upper bounds a,b, filling the more profitable group first.
int costs(Side x,Side y,int p){
    int q=x.z-T(x.m,2),s=y.z-T(y.m,2);
    int a=min(10-x.m,12-x.n),b=min(10-y.m,12-y.n);
    if(s<q){swap(s,q);swap(a,b);}
    return s*min(a,p)+q*min(b,max(0,p-a));
}

void forward(int n,int flag){
    auto& d=dp[n][flag];
    // flag = 1 if at least one gate has occurred outside the frames
    // of the chosen maximal chain. All updates take maxima.
    int plain[9]={};
    int glue[9][17]={};
    // Each entry of glue[r][p] bounds the old count plus a crossing
    // term into a fresh chain vector of total size at most p.
    for(int r=4;r<=8;r++)for(int p=0;p<=16;p++){
        int z=d.chain[r][p];
        if(!z)continue;
        update(plain[r],z);
        for(int f=0;f<=16;++f)update(glue[r][f],z+cross[r][p][f]);
    }
    for(auto const& [k,z]:d.conc){
        auto [u,a,A,v,b,B]=k;
        int r=u+v;
        update(plain[r],z);
        Side x(u,a,A),y(v,b,B);
        for(int f=0;f<=16;++f)update(glue[r][f],z+costs(x,y,f));
    }
    for(int r=4;r<=8;++r)if(plain[r]){
        for(int p=0;p+n<=maxN;p++){
            int z=glue[r][min(20-r,p)]+outer(p+r,r)-T(r);
            update(ans[n+p][flag||p],z);
        }
        for(int t=4;t<=8;++t)for(int k=0;k+n+t<=maxN;++k){
            int z=glue[r][min(20-r,t+k)]+four(r,t,k)-T(r);
            dp[n+t+k][flag||k].simple(t,r+k,z);
        }
        for(int s=1;s<=2;s++){
            int i=r-s;if(i<3||i>6)continue;
            for(int j=3;j<=6;++j)for(int k=0;i+j+k<=30&&n+j+k<=maxN;++k){
                // advance3 already excludes the initial frame.
                int z=glue[r][min(20-r,k+j)]+advance3(i,j,s,k);
                dp[n+j+k][flag||k].simple(j+s,k+i,z);
            }
        }
    }

    // When just two blocks change, only the two complementary
    // groups of this partition can remain nonempty. Of c new
    // gates, w are in the two new blocks.
    auto next=[n,flag](Side x,Side y,int value){
        for(int c=2;n+c<=maxN&&x.n+c<=12;++c)for(int w=2;w<=min(c,4);++w){
            int d=c+pairs(w);
            auto& dst=dp[n+c][flag||(c>w)];
            dst.put(Side(w,x.n+c,x.z+d),y,value+d*y.z);
        }
    };
    for(auto const& [k,z]:d.conc){
        auto [u,a,A,v,b,B]=k;
        Side x(u,a,A),y(v,b,B);
        next(x,y,z);next(y,x,z);
    }
    for(int r=4;r<=8;++r)if(plain[r]){
        for(int u=2;u<=4;u++)if(valid(u,r)){
            int v=r-u;
            // A change to another partition starts with empty groups.
            next(Side(u),Side(v),plain[r]);
            for(int p=0;p<=16;++p)if(int z=d.chain[r][p]){
                for(int a=0;a<=min(10-u,p);a++)
                    for(int b=0;b<=min(10-v,p-a);b++)
                        next(Side(u,a),Side(v,b),z);
            }
        }
    }
}

}
int main(){
    makeCross();
    std::puts(" n   states0 states1    full  other  width3");
    int peak=0;
    for(int n=4;n<=maxN;++n){
        for(int r=4;r<=min(n,8);++r)
            dp[n][n>r].simple(r,n-r,outer(n,r));
        forward(n,0);forward(n,1);
        for(int v:{ans[n][0],ans[n][1],W(n)}){
            if(n<=54)assert(v<=1588);
            if(n==55)assert(v<=1638);
            peak=max(peak,v);
        }
        if(n==55)assert(ans[n][1]<=1613);
        std::printf("%2d %7zu %7zu %7d %6d %7d\n",n,dp[n][0].conc.size(),
          dp[n][1].conc.size(),ans[n][0],ans[n][1],W(n));
    }
    assert(peak==1713&&ans[56][0]==peak);
    std::puts("upper bound 1713");
}
