// Independent enumeration by parity at each ordinary distance.
// For one chosen site in each reflected pair, solve for its color.
// Output is the label and the low 2p bits of T + J_(2p).
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <algorithm>
using I = __uint128_t;
using U = std::uint64_t;
I bit(int i){ return I(1)<<i;}
std::string hx(I x) {
    std::string out;
    do {out="0123456789abcdef"[x&15]+out; x>>=4;} while(x);
    return out;
}
int lead(I v) {
    return U(v>>64)? 127-__builtin_clzll(U(v>>64)) : 63-__builtin_clzll(U(v));
}
int wt(I v){return __builtin_popcountll(U(v)) + __builtin_popcountll(U(v>>64)); }
struct Count {U nonempty=0, count=0; int largest=0;};
struct Engine {
 int p,h,n,m;
 I cut, base=0, reverse=0;
 I changes[4][256]{};
 Engine(int pp):p(pp),h(2*pp),n(2*h),m(pp/2),cut(bit(h)-1) {
   for(int i=0;i<h;i++) if (i%4<2) {base |= bit(i); reverse |= bit(h-1-i);}
   for(int r=0;r<4;r++) for(int b=0;b<256;b++) for(int k=0;k<8;k++) if((b>>k)&1){
     int i=8*r+k+1;
     if(i<=m) for(int a:{i,p-1-i}) changes[r][b]|=bit(a)|bit(p+a);
   }
 }
 // z_i is the color at the selected member of the mirror pair i,n-1-i.
 // At a lag, add 1+z_i+z_j for each edge of S. Substitute z_0=1.
 I lag(int d,I a,I b,I ar,I br){
     I c, row, starts;
     if(d>=h){
       starts=a&(br>>(d-h)); c=b&(ar>>(d-h)); row=c|starts;
     } else {
       I within=(a&(a>>d)) | (b&(b>>d));
       starts=a&(br<<(h-d)); c=b&(ar<<(h-d));
       row=(within^(within<<d))^(starts|c);
       starts^=within;
     }
     return row ^ (wt(starts)&1);
 }
 void visit(U label, Count& result, bool audit=false){
   I w=0;
   for(int j=0;j<4;j++) w ^= changes[j][(label>>(8*j))&255];
   I a=base^w, b=a^cut, ar=reverse^w, br=ar^cut;
   if(audit){
     std::vector<int> sites(h);
     for(int i=0;i<h;i++) sites[i]=((a>>i)&1)? i : n-1-i;
     std::vector<I> eq(n);
     for(int i=0;i<h;i++) for(int j=0;j<i;j++) eq[std::abs(sites[i]-sites[j])] ^= bit(i)^bit(j)^1;
     for(int d=n-1;d>0;--d) if(eq[d]!=lag(d,a,b,ar,br)) throw std::runtime_error("wrong equation");
   }
   I basis[122]{};
   int free=h-1;
   for(int d=n-1;d>0;--d){
     I v=lag(d,a,b,ar,br);
     while(v>1){
        int k=lead(v);
        if(!basis[k]) {basis[k]=v; --free; break;}
        v ^= basis[k];
     }
     if(v==1) return;
   }
   if(free>25) throw std::runtime_error("kernel too large");
   result.nonempty++;
   result.count+=U(1)<<free;
   result.largest=std::max(result.largest,free);
   for(U id=0;id<(U(1)<<free);id++) {
     U tt=id;
     I z=1;
     for(int k=1;k<h;k++) {
       if(!basis[k]) {if(tt&1) z|=bit(k); tt>>=1;}
       else if(wt(basis[k]&z)&1) z|=bit(k);
     }
     std::cout<<label<<" "<<hx(a^z)<<"\n";
   }
 }
};
int main(int argc,char** argv){
 if(argc!=4) throw std::runtime_error("p begin end");
 int p=std::stoi(argv[1]); U first=std::stoull(argv[2]), stop=std::stoull(argv[3]);
 if(p<5 || p>61 || p%4!=1 || !first || first>=stop || stop>(U(1)<<(p/2))) return 1;
 Engine eng(p); Count ct;
 for(U label=first; label<stop; label++) eng.visit(label,ct,p<=13 || !(label%8191));
 std::cout<<"totals "<<p<<" "<<first<<" "<<stop<<" "<<ct.nonempty<<" "<<ct.count<<" "<<ct.largest<<"\n";
 if(!std::cout) throw std::runtime_error("output");
}
