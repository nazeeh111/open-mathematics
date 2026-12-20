// Independent residue enumeration by first moments. For both words
// the last (largest) support point is determined by the other points.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <cstdio>
#include <vector>
#include <unordered_map>
using namespace std;
using U=uint64_t;
struct Word{U plus=0,minus=0;};
using Key=uint32_t;
static unordered_map<Key,vector<Word>> index_words;
int weight;bool first;
int s[8];
U generated,pairs;
static U rot(U x,int j){return (x>>j)|((x&((U(1)<<j)-1))<<(37-j));}
static int count(U x){return __builtin_popcountll(x);}
static Key signature(Word a){
    Key z=0;
    for(int j=1;j<=18;j++){
        U x=rot(a.plus,j),y=rot(a.minus,j);
        int v=count((x&a.plus)|(y&a.minus))-count((x&a.minus)|(y&a.plus));
        z=3*z+(9+(first?v:-v))%3;
    }
    return z;
}
static void output(Word w){
    for(int j=0;j<37;j++)cout<<(((w.plus>>j)&1)?'2':((w.minus>>j)&1)?'0':'1');
}
static void choose(int j,int lo,int sum,Word w){
    if(j==weight-1){
        int b=(37*9-sum*s[j])%37;
        if(b<lo)return;
        (s[j]==1?w.plus:w.minus)|=U(1)<<b;
        generated++;
        Key key=signature(w);
        if(first)index_words[key].push_back(w);
        else if(auto it=index_words.find(key);it!=index_words.end())
            for(Word other:it->second){output(other);cout<<' ';output(w);cout<<'\n';pairs++;}
        return;
    }
    for(int b=lo;b<=37-weight+j;b++){
        Word v=w;
        (s[j]==1?v.plus:v.minus)|=U(1)<<b;
        choose(j+1,b+1,sum+b*s[j],v);
    }
}
int main(){
    for(int i=1;i<=4;i++){
        index_words.clear();
        for(int k=0;k<=1;k++){
            first=k==0;
            weight=first?i:8-i;
            generated=pairs=0;
            for(int mask=0;mask<(1<<weight);mask++){
                int sum=0;
                for(int j=0;j<weight;j++){
                    s[j]=(mask>>j)&1?1:-1;
                    sum+=s[j];
                }
                if((sum+9)%3==1)choose(0,0,0,Word{});
            }
            cerr<<i<<" "<<weight<<" "<<generated<<" "<<pairs<<"\n";
        }
    }
}
