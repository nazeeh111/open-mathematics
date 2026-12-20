// Capacity after folding into mirror orbits at spacing five. For each
// subset of the four classes, count the available pairs of opposite signs.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <map>
#include <set>
#include <ctime>
using namespace std;
using Code=uint64_t;
int R(int i){return (169-i)%40;}
int groupOf(int l){return min(l%40,R(l));}
int main(){
 int t,d;Code key;string line;
 map<pair<int,int>,set<Code>> old,cur;
 int n=0;long long total=0;
 while(cin>>t>>d>>key>>line){
   assert(line.size()==64);
   old[{t,d}].insert(key);total++;
   int rooms[40]{},slots[40]{},need[16]{},room[16]{},j=0;
   for(int i=0;i<85;i++)rooms[groupOf(i)]++;
   for(int r=0;r<5;r++)if(t>>r&1){
     int e=0;
     for(int c=0;c<16;c++){
        int i=r+5*(c%8)+d*(c/8),a=abs(line[j*16+c]-'I'),g=groupOf(i);
        rooms[g]-=a;e+=a;slots[g]|=1<<j;
     }
     need[1<<j]=(20+5*(e&1)-e)/2;
     assert(need[1<<j]>=0);j++;
   }
   for(int r=0;r<40;r++)if(rooms[r]){
     assert(rooms[r]>0&&rooms[r]%2==0);
     for(int m=1;m<16;m++)if(slots[r]&m)room[m]+=rooms[r]/2;
   }
   bool ok=true;
   for(int m=1;m<16;m++){
       if(m&(m-1))need[m]=need[m&(m-1)]+need[m&-m];
       if(need[m]>room[m])ok=false;
   }
   assert(need[15]==room[15]);
   if(ok){
     cur[{t,d}].insert(key);n++;cout<<t<<" "<<d<<" "<<key<<" "<<line<<"\n";
   }
 }
 assert(cin.eof());
 size_t p=0;
 for(auto&[k,v]:old){cerr<<k.first<<" "<<k.second<<" "<<v.size()<<" "<<cur[k].size()<<"\n";p+=cur[k].size();}
 cerr<<"total "<<total<<" survivors "<<n<<" keys "<<p<<endl;
 return !cout.flush();
}
