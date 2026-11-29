// Two cyclic orbits of size m. Each row stores the offsets of a relation.
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using Mask = unsigned;
using Matrix = std::array<Mask,4>;
int main(int argc, char** argv) {
    int m = argc > 1 ? std::atoi(argv[1]) : 13;
    if (m < 2 || m > 13) return 2;
    Mask size = 1u << m, full = size-1;
    auto rotate = [=](Mask x,int d){return ((x << d)|(x >> (m-d))) & full;};
    std::vector<Mask> rev(size), self;
    for (Mask x=0;x<size;x++) {
        for (int i=0;i<m;i++) if (x>>i&1) rev[x] |= 1u<<((m-i)%m);
        if (rev[x]==x && !(x&1)) self.push_back(x);
    }
    auto sum = [&](Mask x, Mask y){
        Mask s=0;
        while(x) {s |= rotate(y,__builtin_ctz(x)); x &= x-1;}
        return s;
    };
    auto product = [&](Matrix x, Matrix y){
        Matrix z{};
        for(int i=0;i<2;i++) for(int j=0;j<2;j++)
            z[2*i+j]=sum(x[2*i],y[j]) | sum(x[2*i+1],y[2+j]);
        return z;
    };
    Matrix id{1,0,0,1}, universal{full,full,full,full};
    for (Mask cross=1;cross<size;cross++){
        bool first=true;
        for(int d=0;d<m;d++) if (rotate(cross,d)<cross || rotate(rev[cross],d)<cross) first=false;
        if (!first) continue;
        for(Mask left:self) for(Mask right:self){
            if(left>right) continue;
            Matrix a{left,cross,rev[cross],right}, aa=product(a,a), b{},c{};
            bool possible=true;
            for (int t=0;t<4;t++){
                possible &= (aa[t] & a[t])==a[t];
                b[t]=aa[t] & ~(a[t]|id[t]);
                c[t]=full & ~(aa[t]|a[t]|id[t]);
            }
            if(!possible || !(b[0]|b[1]) || !(c[0]|c[1])) continue;
            std::array<Matrix,4> atoms{id,a,b,c};
            for (int i=1;i<4 && possible;i++) for(int j=i;j<4 && possible;j++){
                Matrix wanted=universal;
                for(int t=0;t<4;t++){
                    if(i!=j) wanted[t] &= ~id[t];
                    if(i==1 && j==1) wanted[t] &= ~c[t];
                    if(i==1 && j==3) wanted[t] &= ~a[t];
                }
                possible = product(atoms[i],atoms[j])==wanted;
            }
            if(possible){std::cout<<m<<" "<<left<<" "<<cross<<" "<<right<<"\n";return 0;}
        }
    }
    std::cout<<"no witness for orbit size "<<m<<"\n";
}
