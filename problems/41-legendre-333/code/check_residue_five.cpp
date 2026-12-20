// Independent list enumeration with a different split and coordinates.
// The five largest free indices fix the shard. No Gray walk is used.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
using U=uint64_t;
using Z=int64_t;
using Row=array<int,37>;
using Key=array<array<int,2>,18>;
struct Entry {U signs;Key key;};
static int cs[333];
static vector<Entry> small[13];
static vector<int> free_idx;
static U count_all,count_ok,sig;
static Key eval_word(const Row& row) {
    Key f{};
    for(int l=0;l<18;l++){
        int j=(7*l)%18+1;
        int a=0,b=0;
        for(int i=0;i<37;i++){
            int k=(i*j%37)*9;
            a+=cs[k]*row[i];
            b+=cs[(k+111)%333]*row[i];
        }
        f[l]={{2*a+b,b}};
    }
    return f;
}
static int sum_word(const Row& row){
    int z=0;
    for(int c:row)z+=c;
    return z;
}
static void search(const Row& row,U signs) {
    int rem=1-sum_word(row);
    if(rem>36||rem<-36)return;
    assert((rem+36)%6==0);
    Key f=eval_word(row);
    auto &items=small[(rem+36)/6];
    count_all+=items.size();
    for(auto& entry:items){
        int d=0;
        for(;d<18;d++){
            Z a=f[d][0]+entry.key[d][0],b=f[d][1]+entry.key[d][1];
            if(a*a+3*b*b>3LL*25846200*25846200)break;
        }
        if(d==18){
            U x=signs|entry.signs;
            sig+=x;
            count_ok++;
            cout<<x<<"\n";
        }
    }
}
int main(int argc,char** argv){
    assert(argc==4);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int h=atoi(argv[1]),start=atoi(argv[2]),stop=atoi(argv[3]);
    assert(h>=0&&h<=5);
    int u;if(!(cin>>u)||u!=25846028)abort();
    for(int& v:cs)if(!(cin>>v))abort();
    Row fixedpart{};
    static constexpr int preset[6][3]={{-1,0,-1},{5,0,-1},
        {1,1,-1},{-5,1,-1},{1,-5,-1},{1,1,5}};
    for(int i=0;i<3;i++)fixedpart[i]=preset[h][i];
    for(int i=0;i<37;i++)if(fixedpart[i]==0)free_idx.push_back(i);
    int n=int(free_idx.size()),length=1<<(n-15);
    assert(start>=0&&stop<=32*length&&stop==start+length&&start%length==0);
    int part=start/length;
    int b=part^(part/2);
    U prescribed=U(b)<<(n-5);
    for(int k=n-5;k<n;k++)fixedpart[free_idx[k]]=(prescribed>>k&1)?3:-3;
    // Use alternate positions in the lower block of 24.
    vector<int> on,off;
    for(int k=0;k<n-5;k++){
        if(k<24&&k%2==1)on.push_back(k);else off.push_back(k);
    }
    assert(on.size()==12&&on.size()+off.size()==free_idx.size()-5);
    for(unsigned m=0;m<(1u<<on.size());m++){
        Row row{};
        U chosen=0;
        for(unsigned j=0;j<on.size();j++){
            int k=on[j],x=m>>j&1;
            chosen|=U(x)<<k;
            row[free_idx[k]]=x?3:-3;
        }
        small[(sum_word(row)+36)/6].push_back({chosen,eval_word(row)});
    }
    for(unsigned m=0;m<(1u<<off.size());m++){
        Row row=fixedpart;
        U chosen=prescribed;
        for(unsigned j=0;j<off.size();j++){
            int k=off[j],x=m>>j&1;
            chosen|=U(x)<<k;
            row[free_idx[k]]=x?3:-3;
        }
        search(row,chosen);
    }
    cerr<<h<<" "<<start<<" "<<stop<<" "<<count_all<<" "<<count_ok<<" "<<sig<<"\n";
}
