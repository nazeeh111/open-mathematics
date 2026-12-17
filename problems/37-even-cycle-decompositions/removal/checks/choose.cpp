// Find a removable cycle avoiding the specified vertex, with a
// clique test on the suppressed residual multigraph. Input is graph6.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using U=uint32_t;
constexpr int N=15;
int n,start,root,goal,seq[N];
U bit(int i){return 1u<<i;}
int first(U x){return __builtin_ctz(x);}
int countbits(U x){return __builtin_popcount(x);}
struct Graph {
  U adj[N]{}, incidence[N]{};
  int both[2*N]{}, idx[N][N]{}, m=0;
  void add(int i,int j){
    if(i==j||m>=2*N)throw runtime_error("bad graph");
    idx[i][j]=idx[j][i]=m;
    adj[i]|=bit(j);adj[j]|=bit(i);
    incidence[i]|=bit(m);incidence[j]|=bit(m);both[m++]=i+j;
  }
  bool smallcut(U vs,int k)const{
    // Test every bipartition, holding a vertex fixed.
    vs&=vs-1;
    for(U a=vs;a;a=(a-1)&vs){
      if(k>4&&(countbits(a)==1||a==vs))continue;
      U c=0;for(U u=a;u;u&=u-1)c^=incidence[first(u)];
      if(countbits(c)<k)return true;
    }
    return false;
  }
  bool clique(U vs)const{
    for(U v=vs;v;v&=v-1){
      U nbr=adj[first(v)]&vs;
      for(U w=nbr;w;w&=w-1){
        U common=nbr&adj[first(w)];
        for(U t=common;t;t&=t-1)if(adj[first(t)]&common)return true;
      }
    }
    return false;
  }
}G;
int chordCount;
bool ok(U C,U E){
 U V=(bit(n)-1)^C;
 Graph H;
 U z=(bit(2*n)-1)^E;
 int chord=0;
 for(U x=V;x;x&=x-1){
    int i=first(x);
    while(G.incidence[i]&z){
      int j=i,l=0;
      do{
        U t=G.incidence[j]&z;
        if(!t)return false;
        int k=first(t);z^=bit(k);j=G.both[k]-j;
        if(++l>3)return false;
      }while(C&bit(j));
      if(i==j)return false;
      if(l==3&&++chord>2)return false;
      H.add(i,j);
    }
 }
 if(z||H.clique(V&(root==n?V:~bit(root)))||H.smallcut(V,4))return false;
 chordCount=chord;
 return true;
}
bool rec(U C,U E,int k){
 int i=seq[k-1];
 if(k==goal){
    return (G.adj[i]&bit(start)) && seq[1]<i && ok(C,E|bit(G.idx[i][start]));
 }
 U t=G.adj[i]&~C&~bit(root)&~(bit(start)-1);
 for(;t;t&=t-1){
    int j=seq[k]=first(t);
    if(rec(C|bit(j),E|bit(G.idx[i][j]),k+1))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)throw runtime_error("two inclusive order bounds required");
 const int low=stoi(argv[1]),high=stoi(argv[2]); if(high>N)throw runtime_error("order");
 string s;long raw=0,inputs=0,goals=0,bad=0;
 while(cin>>s){
    n=s[0]-63;if(n>high)break;if(n<low)continue;
    ++raw;
    G=Graph{};U all=bit(n)-1,roots=all;
    int k=0;
    for(int j=0;j<n;j++)for(int i=0;i<j;i++,k++){
       if((s.at(1+k/6)-63)&(32>>(k%6))){
          for(U t=G.adj[i]&G.adj[j];t;t&=t-1)roots&=bit(i)|bit(j)|bit(first(t));
          G.add(i,j);
       }
    }
    if(!roots||G.smallcut(all,6))continue;
    ++inputs;
    if(roots==all && n!=8)roots|=bit(n);
    for(;roots;roots&=roots-1){
       root=first(roots);bool good=false;++goals;
       for(goal=4;goal<=n-2;goal+=2){
          for(start=0;start+goal<=n;start++)if(start!=root){
             seq[0]=start;
             if(rec(bit(start),0,1)){good=true;break;}
          }
          if(good)break;
       }
       if(!good){++bad;cerr<<"fail "<<s<<" "<<root<<'\n';continue;}
       cout<<s<<" "<<root<<" ";for(int i=0;i<goal;i++)cout<<char('a'+seq[i]);cout<<'\n';
    }
 }
 cerr<<"orders "<<low<<"-"<<high<<" raw "<<raw<<" graphs "<<inputs<<" tests "<<goals<<" failures "<<bad<<endl;
 return bad!=0;
}
