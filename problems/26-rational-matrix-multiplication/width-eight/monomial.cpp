// Enumerate channel permutations and relative signs for D(X)=X+P X Q.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>

using Matrix = std::array<int,16>;
using Pair = std::array<Matrix,2>;
struct Relation {
    int live;      // two bits indicate nonzero factors
    int numer,denom; // second/first if proportional; denom=0 otherwise
};
Relation relation(const Pair &v) {
    int mask=0,first=-1;
    for(int j=0;j<16;j++){
        if(v[0][j]) { mask|=1; first=j; }
        if(v[1][j]) mask|=2;
    }
    if(mask!=3) return {mask,0,0};
    int a=v[0][first], b=v[1][first];
    for(int j=0;j<16;j++) if(v[1][j]*a!=v[0][j]*b) return {3,0,0};
    return {3,b,a};
}
int rank_cost(Relation a,Relation b){
    int mask=a.live&b.live;
    if(mask!=3) return mask!=0;
    if(!a.denom && !b.denom) return 2;
    if(a.denom && b.denom && a.numer*b.numer==-a.denom*b.denom) return 0;
    return 1;
}
int main(){
    std::array<Matrix,48> right{},output{};
    for(int r=0;r<48;r++) for(auto p:{&right[r],&output[r]}) for(int &x:*p)
        if(!(std::cin>>x) || x < -1000 || x>1000) return 1;
    long long checked=0;
    std::array<long long,97> histogram{};
    int best=97,bestp=0,bestq=0,bestsign=0;
    std::array<int,8> bestwire{};
    for(int chosen=0;chosen<256;chosen++){
        if(__builtin_popcount((unsigned)chosen)!=4) continue;
        std::array<int,4> first{},second{};
        int l=0,m=0;
        for(int j=0;j<8;j++) {
            if(chosen>>j&1) first[l++]=j;
            else second[m++]=j;
        }
        do {
            for(int signs=0;signs<16;signs++){
                std::array<std::array<Relation,48>,15> vr{},wr{};
                for(int mask=1;mask<15;mask++){
                    for(int r=0;r<48;r++){
                        Pair v{},w{};
                        for(int k=0;k<4;k++){
                            int a=first[k],b=second[k],s=(signs>>k&1)?-1:1;
                            for(int i=0;i<4;i++){
                                v[a/4][4*i+k]+=right[r][4*i+a%4];
                                w[a/4][4*k+i]+=output[r][4*(a%4)+i];
                                if(mask>>i&1){
                                    v[b/4][4*i+k]+=s*right[r][4*i+b%4];
                                    w[b/4][4*k+i]+=s*output[r][4*(b%4)+i];
                                }
                            }
                        }
                        vr[mask][r]=relation(v);
                        wr[mask][r]=relation(w);
                    }
                }
                for(int p=1;p<15;p++) for(int q=1;q<15;q++){
                    int cost=0;
                    for(int r=0;r<48;r++) cost+=rank_cost(vr[p][r],wr[q][r]);
                    ++histogram[cost];
                    ++checked;
                    if(cost<best){
                        best=cost; bestp=p;bestq=q;bestsign=signs;
                        for(int k=0;k<4;k++){bestwire[k]=first[k];bestwire[4+k]=second[k];}
                    }
                }
            }
        } while(std::next_permutation(second.begin(),second.end()));
    }
    std::cout<<"Tested "<<checked<<" minimum "<<best<<" count "<<histogram[best]<<"\n";
    std::cout<<"Masks "<<bestp<<' '<<bestq<<" signs "<<bestsign<<" wires";
    for(int i:bestwire) std::cout<<' '<<i;
    std::cout<<'\n';
    return checked==5268480?0:1;
}
