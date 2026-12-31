// Exhaust the small boxes in the opposite-color case for the two paths.
// All lengths are c*sqrt(D) or smaller. Use both signs of q and all eight
// orientations per unit square. Each label denotes a physical paper center.
#include "oblique.hpp"
#include <queue>

vector<int> coloring(const Oblique& box) {
    // Color the vertex playing the role of the SW corner of an oriented
    // square. A quarter-turn or a unit move changes its color.
    vector<int> col(4*box.n,-1);
    queue<int> pending;
    col[0]=0; pending.push(0);
    while (!pending.empty()) {
        int t=pending.front(); pending.pop();
        for(int r : {rotateFrame(t,1),box.step(t,0)}) {
            if(col[r]<0){col[r]=1-col[t];pending.push(r);}
            check(col[t]!=col[r],"inconsistent vertex colors");
        }
    }
    check(find(col.begin(),col.end(),-1)==col.end(),"incomplete coloring");
    return col;
}

struct Counts {
    int starts=0, live=0, same=0, opposite=0;
};
Counts solve(const Oblique& box) {
    int area=box.n;
    auto col=coloring(box);
    using Mask=vector<uint64_t>;
    array<set<Mask>,2> known;
    vector<int> used(area,-1);
    Counts c;
    for(int sign : {1,-1}){
        fill(used.begin(),used.end(),-1);
        for(int seed=0;seed<4*area;seed++) {
            int t=seed;
            // Reversing paper north exchanges the two ends of the left side.
            int color=col[seed]^(sign<0);
            c.starts++;
            Mask mask((area+63)/64,0);
            int j=0;
            for(;j<area/2;j++) {
                int cell=t/4;
                if(used[cell]==seed) break;
                used[cell]=seed;
                mask[cell/64]|=uint64_t(1)<<(cell%64);
                // Cell j is followed by a step in NN EE NN EE ... NN.
                if(j+1<area/2) t=box.step(t,(j%4<2)?(sign==1?1:3):0);
            }
            if(j!=area/2)continue;
            c.live++;
            known[color].insert(mask);
        }
    }
    for(int z : {0,1}) for(Mask mask:known[z]){
        for(auto& x:mask)x=~x;
        if(area%64)mask.back()&=(uint64_t(1)<<(area%64))-1;
        c.same+=known[z].count(mask);
        if(!z)c.opposite+=known[1].count(mask);
    }
    return c;
}

int main(){
  try{
    int grid=0,oblique=0,possible=0,good=0,mixed=0;
    long long seeds=0;
    cout<<"p q a b c length starts live same opposite\n";
    for(int p=1;p<=20;p++)for(int q=1-p;q<p;q++){
        int D=p*p+q*q;
        if(D%2==0||gcd(p,abs(q))!=1)continue;
        for(int c=1;D*c*c<=400;c++)
            for(int b=1;b<=c;b++)for(int a=1;a<=b;a++){
                int n=D*(a*b+b*c+c*a);
                if(n<=7||n%16!=7)continue;
                auto r=solve(Oblique({a,b,c},p,q));
                cout<<p<<" "<<q<<" "<<a<<" "<<b<<" "<<c<<" "<<n<<" "
                    <<r.starts<<" "<<r.live<<" "<<r.same<<" "<<r.opposite<<"\n";
                check(r.starts==16*n,"orientation count");
                if(q==0)grid++; else oblique++;
                seeds+=r.starts;
                possible+=r.live>0;
                good+=r.same>0;
                mixed+=r.opposite>0;
            }
    }
    cout<<"Grid "<<grid<<", tilted "<<oblique<<", seeds "<<seeds<<".\n"
        <<"One path "<<possible<<", equal colors "<<good<<", opposite colors "<<mixed<<".\n";
    check(grid==134 && oblique==64 && good>0 && mixed==0,"unexpected path results");
  }catch(const exception& e){cerr<<"Rejected: "<<e.what()<<endl;return 1;}
}
