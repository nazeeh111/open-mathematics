// Conditional counts for ten columns in F_5^3.
// Each coordinate ranges over a translate of {0,s,2s}, s in {1,2}.
// The first two output coordinates are fixed, and the third is tested.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Counts = std::array<int,125>;
using Row = std::array<int,10>;
int plus[125][125];
Row u{}, v{}, w{};
int sizes[25];
long long rows, grids, fibres;
int best_num, best_den, low;

void test(const Counts &a) {
    ++grids;
    for (int r=0;r<25;++r) {
        ++fibres;
        int s=0, high=0;
        for(int t=r;t<125;t+=25){
            s += a[t];
            high=std::max(high,a[t]);
        }
        if(4*high>=s) throw std::logic_error("non-strict bound");
        low=std::min(low,s);
        if(high*best_den > best_num*s) {best_num=high; best_den=s;}
    }
}
void extend(int j, const Counts &a) {
    if(j==10){test(a);return;}
    int x=u[j]+5*v[j]+25*w[j];
    for(int step=1;step<=2;++step){
        int b=step==1?x:plus[x][x];
        int c=plus[b][b];
        Counts next{};
        for(int i=0;i<125;++i)
            next[i]=a[i]+a[plus[i][b]]+a[plus[i][c]];
        extend(j+1,next);
    }
}
void lifts(int j) {
    if(j==10){
        ++rows;
        extend(0,Counts{1});
        return;
    }
    for(int z=0;z<5;++z) {
        // Fix a shear in both coordinates and scale the last coordinate.
        if((j==0||j==2) && z!=0) continue;
        if(j==1 && z!=1) continue;
        if(j>0 && u[j]==u[j-1] && v[j]==v[j-1] && z==w[j-1]) continue;
        // Lines missing the vertical point have equations z = ax+by.
        std::array<int,5> touched{};
        int n=0;
        bool valid=true;
        for(int i=0;i<25;++i) if((u[j]*(i%5)+v[j]*(i/5))%5==z){
            touched.at(n++)=i;
            valid &= sizes[i]<3;
        }
        if(n!=5) throw std::logic_error("invalid direction");
        if(!valid) continue;
        w[j]=z;
        for(int i:touched) ++sizes[i];
        lifts(j+1);
        for(int i:touched) --sizes[i];
    }
}
void run(const std::array<int,6> &multiplicities) {
    rows=grids=fibres=0;
    best_num=0;best_den=1;low=59049;
    int col=0;
    for(int j=0;j<6;++j) {
        std::cout<<multiplicities[j];
        for(int l=0;l<multiplicities[j];++l){
            u.at(col)=(j==5?0:1);
            v.at(col)=(j==5?1:j);
            ++col;
        }
    }
    if(col!=10) throw std::logic_error("column count");
    lifts(0);
    if(!rows || grids!=1024*rows || fibres!=25*grids)
        throw std::logic_error("incomplete");
    std::cout<<" rows "<<rows<<" grids "<<grids<<" fibres "<<fibres
             <<" minimum "<<low<<" maximum "<<best_num<<"/"<<best_den<<std::endl;
}
}
int main() {
    for(int i=0;i<125;++i) for(int j=0;j<125;++j)
        plus[i][j]=(i+j)%5+5*((i/5+j/5)%5)+25*((i/25+j/25)%5);
    run({2,2,2,2,2,0});
    run({2,2,2,2,1,1});
}
