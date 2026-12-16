#pragma once
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
constexpr unsigned bit(int j){return 1u<<j;}
using G=array<unsigned,n>;
using Counts=array<uint64_t,n>;
using Matrix=array<Counts,n>;
int low(unsigned s){return __builtin_ctz(s);}
static uint64_t countCycles(const G& g){
    // Root each cyclic word at its least label.
    static Counts p[1<<(n-1)];
    uint64_t sum=0;
    for(int r=0;r<n-2;r++){
        unsigned lim=bit(n-1-r);
        fill(p,p+lim,Counts{});
        p[0][r]=1;
        for(unsigned used=0;used<lim;used++){
            unsigned avail=(lim-1-used)<<(r+1);
            for(int i=r;i<n;i++)if(p[used][i]){
                if(g[i]&bit(r)){
                    assert(__builtin_popcount(used)>=2);
                    sum+=p[used][i];
                }
                for(unsigned v=g[i]&avail;v;v&=v-1){
                    int j=low(v);
                    p[used|bit(j-r-1)][j]+=p[used][i];
                }
            }
        }
    }
    return sum;
}
static Matrix paths(const G& g){
    // Unrestricted start label, no visited-set subtraction.
    Matrix result{};
    auto walk=[&](auto&& self,int start,int last,unsigned unused)->void{
        ++result[start][last];
        for(unsigned v=g[last]&unused;v;v&=v-1){
            int j=low(v);
            self(self,start,j,unused^bit(j));
        }
    };
    for(int i=0;i<n;i++)walk(walk,i,i,(bit(n)-1)^bit(i));
    return result;
}
