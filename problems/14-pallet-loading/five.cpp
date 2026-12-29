// Independent geometry check for the Cover IIIB data. Only a successful
// layout is used. See Birgin, Lobato and Morabito (2010), section 3,
// Figure 3, for the recursive five-rectangle division.
// Build with c++ -O3 -std=c++17 five.cpp -o five
// Input rows are W H a b goal. Output rows start with the number of
// tiles, followed by (x,y,dx,dy,columns,rows) for each nonempty grid.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>

using std::vector;
using std::min;
using std::max;

constexpr int N = 320;
struct Cut {
    int count=-1, x=0, X=0, y=0, Y=0;
};
struct Rect { int x, y, w, h; };

struct Search {
    int a, b, fill[N]{}, ub[N][N]{};
    vector<int> raster[N];
    Cut cache[N][N];

    int bar(int w, int h, int d) {
        int r=w%d, s=h%d;
        return min(r*s,(d-r)*(d-s));
    }
    Search(int A, int B):a(A),b(B) {
        for (int i=0;i<N;i++) {
            if (i) fill[i]=fill[i-1];
            if ((i>=a && fill[i-a]==i-a) || (i>=b && fill[i-b]==i-b))
                fill[i]=i;
            for (int j=i-1;j>0;j--) if (fill[j]==j) {
                int k=fill[i-j];
                if (k && k<i && (raster[i].empty() || raster[i].back()!=k))
                    raster[i].push_back(k);
            }
        }
        for (int i=0;i<N;i++) for (int j=0;j<N;j++) {
            int w=fill[i],h=fill[j];
            ub[i][j]=(w*h - max(bar(w,h,a),bar(w,h,b)))/(a*b);
        }
    }

    // Use y=Y=0 for a vertical division, x=X=0 for a horizontal
    // division. Otherwise x<X and y<Y define a five-block cut.
    int pieces(int w, int h, Cut c, Rect out[5]) {
        if (!c.y) {
            out[0]={0,0,c.x,h}; out[1]={c.x,0,w-c.x,h}; return 2;
        }
        if (!c.x) {
            out[0]={0,0,w,c.y}; out[1]={0,c.y,w,h-c.y}; return 2;
        }
        out[0]={0,c.y,c.x,h-c.y};
        out[1]={c.x,c.Y,w-c.x,h-c.Y};
        out[2]={c.x,c.y,c.X-c.x,c.Y-c.y};
        out[3]={0,0,c.X,c.y};
        out[4]={c.X,0,w-c.X,c.Y};
        return 5;
    }

    int solve(int w,int h,int goal=0) {
        w=fill[w]; h=fill[h];
        Cut &z=cache[w][h];
        if (z.count>=0) return z.count;
        z={ (w/a)*(h/b), -1 };
        if ((w/b)*(h/a)>z.count) z={(w/b)*(h/a), -2};
        int target=goal?goal:ub[w][h];
        if (z.count>=target) return z.count;
        auto attempt=[&](Cut c) {
            Rect r[5];
            int n=pieces(w,h,c,r), t=0;
            for (int j=0;j<n;j++) t+=ub[r[j].w][r[j].h];
            for (int j=0;j<n;j++) {
                if (t<=z.count) return;
                int u=r[j].w,v=r[j].h;
                t+=solve(u,v)-ub[u][v];
            }
            if (t>z.count) {c.count=t;z=c;}
        };
        for (int x:raster[w]) {
            attempt({0,x});
            if (z.count>=target) return z.count;
        }
        for (int y:raster[h]) {
            attempt({0,0,0,y});
            if (z.count>=target) return z.count;
        }
        for (int x:raster[w]) for (int X:raster[w]) if (x<X)
            for (int y:raster[h]) for (int Y:raster[h]) if (y<Y) {
                attempt({0,x,X,y,Y});
                if (z.count>=target) return z.count;
            }
        return z.count;
    }
    void output(int w,int h,int ox=0,int oy=0) {
        w=fill[w]; h=fill[h];
        auto c=cache[w][h];
        assert(c.count>=0);
        if (!c.count) return;
        if (c.x<0) {
            int u=c.x==-1?a:b,v=c.x==-1?b:a;
            std::cout<<" "<<ox<<" "<<oy<<" "<<u<<" "<<v<<" "<<w/u<<" "<<h/v;
            return;
        }
        Rect r[5]; int n=pieces(w,h,c,r);
        for (int i=0;i<n;i++) output(r[i].w,r[i].h,ox+r[i].x,oy+r[i].y);
    }
};

int main() {
    int w,h,a,b,n;
    while (std::cin>>w>>h>>a>>b>>n) {
        if (!(w>0 && w<N && h>0 && h<N && a>0 && a<N && b>0 && b<N && n>0))
            return 2;
        auto s=new Search(a,b);
        std::cout<<s->solve(w,h,n);
        s->output(w,h);
        std::cout<<"\n";
        delete s;
    }
}
