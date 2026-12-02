// Direct coset-graph check for every cyclic order-four subgroup.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
template<class T>T read_one(){T x{};if(!cin.read((char*)&x,sizeof(x)))throw runtime_error("short input");return x;}
struct Pair {uint64_t a=0,b=0;};
Pair operator^(Pair x,Pair y){return {x.a^y.a,x.b^y.b};}
bool operator==(Pair x,Pair y){return x.a==y.a&&x.b==y.b;}
struct Group {unsigned v,h;};
unsigned field(unsigned a,unsigned b){
 unsigned r=0;for(;b;b>>=1){if(b&1)r^=a;a<<=1;if(a&4)a^=7;}return r;
}
int main() try {
 if(std::endian::native!=std::endian::little)throw runtime_error("little endian required");
 unsigned n=read_one<uint32_t>(),d=read_one<uint32_t>();
 if(n!=15360||d!=113)throw runtime_error("unexpected dimensions");
 static unsigned char mat[256][256];
 for(unsigned a=0;a<256;a++)for(unsigned b=0;b<256;b++)for(unsigned i=0;i<2;i++)for(unsigned j=0;j<2;j++){
   unsigned v=0;for(unsigned k=0;k<2;k++)v^=field((a>>(4*i+2*k))&3,(b>>(4*k+2*j))&3);
   mat[a][b]|=v<<(4*i+2*j);
 }
 static int lookup[65536];fill_n(lookup,65536,-1);
 vector<Group> group(n);vector<array<unsigned,3>> step(n);vector<array<Pair,3>> co(n);
 for(unsigned i=0;i<n;i++){
   group[i]={read_one<uint8_t>(),read_one<uint8_t>()};
   unsigned key=256*group[i].h+group[i].v;
   if(lookup[key]!=-1)throw runtime_error("duplicate element");lookup[key]=i;
   for(auto &s:step[i])s=read_one<uint16_t>();
   for(auto &v:co[i])v={read_one<uint64_t>(),read_one<uint64_t>()};
 }
 auto mul=[&](unsigned i,unsigned j)->unsigned{
   auto x=group[i],y=group[j];int k=lookup[256*mat[x.h][y.h]+(x.v^mat[x.h][y.v])];
   if(k<0)throw runtime_error("product outside group");return k;
 };
 array<unsigned,3> gens={unsigned(lookup[65*256+65]),unsigned(lookup[45*256]),unsigned(lookup[47*256])};
 for(unsigned i=0;i<n;i++)for(unsigned j=0;j<3;j++)
    if(mul(i,gens[j])!=step[i][j])throw runtime_error("wrong Cayley edge");
 vector<int> orbit(n);vector<array<unsigned,4>> fibers;vector<int> queue;
 unsigned checked=0;
 for(unsigned g=0;g<n;g++){
   unsigned sq=mul(g,g),cube=mul(sq,g);
   if(!sq||mul(sq,sq)!=0||g>cube)continue;
   checked++;
   fill(orbit.begin(),orbit.end(),-1);fibers.clear();
   for(unsigned x=0;x<n;x++)if(orbit[x]<0){
     array<unsigned,4> b{x,mul(g,x),mul(sq,x),mul(cube,x)};
     for(unsigned y:b){if(orbit[y]>=0)throw runtime_error("overlapping fibers");orbit[y]=int(fibers.size());}
     fibers.push_back(b);
   }
   if(fibers.size()!=3840)throw runtime_error("coset count mismatch");
   vector<Pair> potentials(fibers.size());vector<bool> seen(fibers.size());
   seen[0]=true;queue={0};
   for(size_t position=0;position<queue.size();position++){
     int i=queue[position];auto f=fibers[i];
     for(unsigned j=0;j<3;j++){
       Pair v=potentials[i];for(unsigned x:f)v=v^co[x][j];
       int y=orbit[step[f[0]][j]];
       if(seen[y]){if(!(v==potentials[y]))throw runtime_error("nonzero transfer cycle");}
       else{seen[y]=true;potentials[y]=v;queue.push_back(y);}
     }
   }
   if(queue.size()!=fibers.size())throw runtime_error("disconnected coset graph");
 }
 if(checked!=1800)throw runtime_error("wrong subgroup count");
 cout<<"All 1800 order-four cyclic subgroups passed the quotient-graph gradient check.\n";
 cout<<"Every projected transfer cycle is zero in the supplied 113-dimensional space.\n";
 return 0;
} catch(const exception&e){cerr<<e.what()<<"\n";return 1;}
