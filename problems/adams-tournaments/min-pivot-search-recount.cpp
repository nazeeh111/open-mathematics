// Direct cycle counts in the fixed graph and in each reversed graph up to symmetry.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
#include <string>
#include <stdexcept>
using namespace std;
using Graph=array<unsigned,22>;
unsigned bit(int v){return 1u<<v;}
int first(unsigned m){return __builtin_ctz(m);}
int vertices=22;
bool arc(int i,int j) {
    if(vertices==20) {
        if(i==j)return false;
        if(i==19)return j<7;
        if(j==19)return i>=7;
        int a=i<7?0:i<11?1:2, b=j<7?0:j<11?1:2;
        if(a!=b)return (b-a+3)%3==1;
        return a==0 ? (j-i+7)%7<=3 : i<j;
    }
    if(i==j)return false;
    if(i==21)return j<9;
    if(j==21)return i>=9;
    int a=i<9?0:(i<14?1:2), b=j<9?0:(j<14?1:2);
    if(a!=b)return (b-a+3)%3==1;
    if(a==0){
        if(i/3!=j/3)return (j/3-i/3+3)%3==1;
        return (j-i+3)%3==1;
    }
    int n=a==1?5:7;
    return (j-i+n)%n<=n/2;
}
int64_t cycles(const Graph& g) {
    int64_t total=0;
    for(int root=0;root<vertices-2;++root) {
        int n=vertices-1-root;
        // A state stores only endpoints in the visited set. Removing the
        // endpoint bit leaves a bijection with n-1 independent mask bits.
        vector<int64_t> dp(static_cast<size_t>(n)<<(n-1));
        const unsigned all=bit(n)-1;
        vector<unsigned> pred(n),rootEdges(n);
        vector<int64_t*> base(n);
        for(int v=0;v<n;++v) {
            base[v]=dp.data()+(static_cast<size_t>(v)<<(n-1));
            for(int u=0;u<n;++u)if(g[root+1+u]&bit(root+1+v))pred[v]|=bit(u);
            rootEdges[v]=(g[root]>>(root+1+v))&1u;
        }
        for(unsigned s=1;s<=all;++s)for(unsigned vs=s;vs;vs&=vs-1){
            int v=first(vs);
            unsigned prev=s^bit(v);
            int64_t val=prev==0?rootEdges[v]:0;
            for(unsigned us=prev&pred[v];us;us&=us-1){
                int u=first(us);
                unsigned index=(prev&(bit(u)-1)) | ((prev>>(u+1))<<u);
                val+=base[u][index];
            }
            unsigned index=(s&(bit(v)-1)) | ((s>>(v+1))<<v);
            base[v][index]=val;
            if(prev && (g[root+1+v]&bit(root)))total+=val;
        }
    }
    return total;
}
string orbit(int i,int j) {
    if(vertices==20) {
        if(i<7 && j<7)return "AA"+to_string((j-i+7)%7);
        string a=i<7?"A":to_string(i), b=j<7?"A":to_string(j);
        return a+"->"+b;
    }
    auto group=[](int v){return v<9?'A':v<14?'B':v<21?'C':'x';};
    char a=group(i),b=group(j);
    string name;name+=a;name+=b;
    if(a!=b)return name;
    if(a=='A')return name+(i/3==j/3?"-same":"-next");
    int n=a=='B'?5:7;return name+to_string((j-i+n)%n);
}
int main(int argc,char**argv) {
    if(argc>1 && string(argv[1])=="20")vertices=20;
    Graph g{};map<string,vector<pair<int,int>>> classes;
    for(int i=0;i<vertices;++i)for(int j=0;j<vertices;++j)if(arc(i,j)){
        g[i]|=bit(j);classes[orbit(i,j)].emplace_back(i,j);
    }
    unsigned count=0;
    for(auto a:g)count+=__builtin_popcount(a);
    if(count!=vertices*(vertices-1)/2)throw logic_error("tournament");
    cout<<"rows";for(int i=0;i<vertices;++i)cout<<" "<<g[i];cout<<endl;
    cout<<"degrees";for(int i=0;i<vertices;++i)cout<<" "<<__builtin_popcount(g[i]);cout<<endl;
    if(argc>1 && string(argv[1])=="rows")return 0;
    int64_t before=cycles(g);
    cout<<"base "<<before<<endl;
    for(auto& [name,edges]:classes){
        auto [i,j]=edges.front();
        g[i]^=bit(j);g[j]^=bit(i);
        int64_t after=cycles(g);
        g[i]^=bit(j);g[j]^=bit(i);
        cout<<name<<" "<<edges.size()<<" "<<i<<" "<<j<<" "<<after<<" "<<after-before<<endl;
    }
}
