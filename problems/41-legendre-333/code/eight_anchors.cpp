// Ternary margins of combined weight eight. The smaller support is at 0,1,...
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <unordered_map>
using namespace std;
using Word=array<int8_t,37>;
using Key=uint32_t;
unordered_map<Key,vector<Word>> lhs;
long long tries[2],hits[2];
int d(int i){return i%37;}
int ds(int i){int j=d(i+37);return min(j,37-j);}
int sizes[2];
using Mask=array<int,7>;
void emit(const Word&v){for(int i:v)putchar('1'+i);}
void visit(int side,Mask& loc){
    int w=sizes[side];
    for(int m=0;m<1<<w;m++){
        if((3*w+w-2*__builtin_popcount((unsigned)m))%3!=1)continue;
        tries[side]++;
        int a[19]={};
        int s[8];
        for(int i=0;i<w;i++){
            s[i]=1-2*((m>>i)&1);
            for(int j=0;j<i;j++)a[ds(loc[i]-loc[j])]+=s[i]*s[j];
        }
        Key k=0;
        for(int i=1;i<=18;i++)k=k*3+(30+(1-2*side)*a[i])%3;
        if(side&&!lhs.count(k))continue;
        Word v{};
        for(int i=0;i<w;i++)v[loc[i]]=s[i];
        if(!side)lhs[k].push_back(v);
        else for(auto &u:lhs.at(k)){
           hits[side]++;
           emit(u);putchar(' ');emit(v);putchar('\n');
        }
    }
}
void choose(int side,Mask& loc,int j){
    if(j==sizes[side]){visit(side,loc);return;}
    for(int i=loc[j-1]+1;i<=37-(sizes[side]-j);i++){
        loc[j]=i;choose(side,loc,j+1);
    }
}
int main(){
    for(int w=2;w<=4;w++){
        lhs.clear();sizes[0]=w;sizes[1]=8-w;
        Mask loc{0,1};
        for(int side=0;side<2;side++){tries[side]=hits[side]=0;choose(side,loc,2-side);}
        fprintf(stderr,"%d %lld %lld %zu %lld\n",w,tries[0],tries[1],lhs.size(),hits[1]);
    }
}
