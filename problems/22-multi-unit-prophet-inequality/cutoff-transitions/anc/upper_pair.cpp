// Optimal value at an upper cutoff with both integer budgets.
// All acceptance tests use integers. V is in units of 1/S and t in 1/W.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using Z = __int128;
constexpr I S = 1000000000000LL, W = I(1) << 56;
using Vec = vector<I>;

void need(bool b) {
    if (!b) { cerr << "invalid upper bound\n"; exit(2); }
}
I up(Z a,I b) { need(a>=0 && b>0); return I((a+b-1)/b); }

// A downward or upward enclosure of W(t/W)^n.
I power(I t,int n,bool high) {
    Z correction = high ? W-1 : 0;
    I z=W;
    while (n) {
        if (n&1) z=I((Z(z)*t+correction)>>56);
        n>>=1;
        if (n) t=I((Z(t)*t+correction)>>56);
    }
    return z;
}

struct Grid {
    int m,R;
    I q,h;
    Vec left[3],now[3];
    I samples=0, panels=0, short_steps=0;
    Grid(int M,int r,I p):m(M),R(r),q(p),h(S/r) {
        need(2<=m && m<=36 && 1<=R && R<=2000 && R*h==S && 0<q && q<S);
        for(int j: {1,2}) {
            left[j].resize(5*R+1);
            now[j].resize(5*R+1);
            for(int i=0;i<=4*R;i++) left[j][i+R]=i*h;
        }
    }
    // The stored grid has integer index i for x=y-b=i/R.
    I value(const Vec& v,int j,int b,I y) const {
        if (!j || y<=0) return 0;
        I d=y-b*S;
        need(0<=d+(2-j)*S && y<=m*S);
        if (d>=4*S) return v[5*R]+(d-4*S);
        int i=int((d+S)/h);
        I r=d+S-i*h;
        if (!r) return v[i];
        return up(Z(h-r)*v[i]+Z(r)*v[i+1],h);
    }

    // Enclose all admissible w at a given y. For a zero target
    // use the boundary t=0 directly.
    pair<I,I> span(I y) const {
        I l=0,r=W;
        if (y>S) {
            while (r-l>1) {
                I a=l+(r-l)/2;
                if (Z(S)*(m-1)*power(a,m,true)<=Z(y-S)*W) l=a;
                else r=a;
            }
        }
        I x=max(y-S,I(Z(S)*m*power(l,m-1,false)/W));
        r=W;
        while (r-l>1) {
            I a=l+(r-l)/2;
            I w=m*power(a,m-1,false), z=(m-1)*power(a,m,false);
            if (Z(q)*w+Z(S-q)*(W+z)>=Z(y)*W) r=a;
            else l=a;
        }
        I z=min(y,up(Z(S)*m*power(r,m-1,true),W));
        need(0<=x && x<=z && z<=y && y-x<=S);
        return {x,z};
    }

    // Upper bound on f(w) for a rational argument.
    I second(I w) const {
        if (w==0) return 0;
        I l=0,r=W;
        while (r-l>1) {
            I a=l+(r-l)/2;
            if (Z(S)*m*power(a,m-1,false)>=Z(w)*W) r=a;
            else l=a;
        }
        return up(Z(w)*(m-1)*r,m*W);
    }

    struct Node { I x,u,d,A,B; };
    struct Trial {
        Grid& grid;
        int j,b;
        I y,peak,tol;
        Node vertex(I w) {
            I z=max(y-S,grid.second(w));
            I u=S+z-y, d=y-w;
            need(0<=u && u<=S && 0<=d && d<=S && u+d>0);
            I a=grid.value(grid.now[j-1],j-1,b,w);
            I v=grid.value(grid.left[j],j,b-1,z);
            peak=max(peak,up(Z(u)*a+Z(d)*v,u+d));
            return {w,u,d,a,v};
        }
        static Z product(const Node& a,const Node& b) {
            return Z(a.u)*b.A + Z(a.d)*b.B;
        }
        static I mass(const Node& a) {return a.u+a.d;}
        void verify(const Node& a,const Node& z) {
            ++grid.panels;
            I c=peak+tol;
            Z mid=product(a,z)+product(z,a);
            Z excess=mid-Z(c)*(mass(a)+mass(z));
            if (excess<=0) return;
            Z l=Z(c)*mass(a)-product(a,a), r=Z(c)*mass(z)-product(z,z);
            need(l>=0 && r>=0);
            // Round the mixed term up and the other two down before squaring.
            Z e=up(excess,S);
            if (e*e<=4*(l/S)*(r/S)) return;
            if (z.x-a.x<=1) {
                peak=max(peak,up(mid,mass(a)+mass(z)));
                ++grid.short_steps;
                return;
            }
            Node m=vertex(a.x+(z.x-a.x)/2);
            verify(a,m);
            verify(m,z);
        }
    };

    I bound(int j,int b,I y) {
        ++samples;
        if (y<=S-q) return 0;
        I base=value(left[j],j,b-1,y-S);
        if (y==m*S) return max(base,value(now[j-1],j-1,b,y));
        auto ends=span(y);
        Trial trial{*this,j,b,y,base,50000};
        auto lo=trial.vertex(ends.first);
        auto hi=trial.vertex(ends.second);
        trial.verify(lo,hi);
        return min(y,trial.peak+trial.tol);
    }

    I solve() {
        for(int b=1;b<=m;b++) {
            for(int j: {1,2}) {
                for(int i=(j-2)*R;i<=min(m-b,4)*R;i++) {
                    I y=b*S+h*i;
                    now[j][R+i]=bound(j,b,y);
                    need(0<=now[j][R+i] && now[j][R+i]<=y);
                }
            }
            for(int j: {1,2}) left[j].swap(now[j]);
        }
        return left[2][R];
    }
};

int main() {
    int m,R,count=0;
    I l,u,p,c;
    while (cin>>m>>l>>u>>p>>c>>R) {
        if (m>36) continue;
        need(m==count+2 && 0<l && l<=u && u<S);
        need(R>0 && R<=2000 && c==2*(S-u));
        Grid g(m,R,p);
        I z=g.solve();
        cout<<m<<" "<<R<<" "<<p<<" "<<z<<" "<<c<<" "<<(c-z)<<" "<<g.samples
            <<" "<<g.panels<<" "<<g.short_steps<<endl;
        need(z<c);
        if (m<=31) {
            Z d=400*Z(c-z);
            need((m+2)*d*d>2*Z(m)*S*S);
        }
        count++;
    }
    need(count==35 && cin.eof());
}
