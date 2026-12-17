// Independent reader. Input is a set of quartic graph6 records of one order.
// Give the file of positive cycle certificates as the sole argument.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void need(bool p,const char* s){if(!p)throw runtime_error(s);}
constexpr int MAXN=15;
using Matrix = array<array<int,MAXN>,MAXN>;
int n;
Matrix A;
void readGraph(const string& s){
 need(!s.empty(),"blank graph");
 n=s[0]-63;
 need(n>=8&&n<=MAXN,"order");
 vector<int> bits;
 for(size_t i=1;i<s.size();i++){
   need(s[i]>=63&&s[i]<=126,"graph6 digit");
   for(int j=5;j>=0;j--)bits.push_back((s[i]-63)>>j&1);
 }
 A={};int k=0;
 for(int j=1;j<n;++j)for(int i=0;i<j;++i)A[i][j]=A[j][i]=bits.at(k++);
 need(int(bits.size())-k<6,"oversized");
 while(k<int(bits.size()))need(!bits[k++],"padding");
 for(int i=0;i<n;i++)need(accumulate(A[i].begin(),A[i].end(),0)==4,"degree");
}
// Every proper subset of size at least two leaving at least two vertices
// must induce at most 2t-3 edges. Enumerate only subsets missing vertex 0.
bool eligible(){
 int ar[MAXN]={},spans[1<<14];spans[0]=0;
 for(int i=1;i<n;i++)for(int j=1;j<n;j++)ar[i-1]|=A[i][j]<<(j-1);
 for(int a=1;a<(1<<(n-1))-1;a++){
   int b=a&(a-1);
   spans[a]=spans[b]+__builtin_popcount(b&ar[__builtin_ctz(a)]);
   if(b&&spans[a]>2*__builtin_popcount(a)-3)return false;
 }
 return true;
}
// Unit capacities on each direction. Augmentation certifies edge connectivity.
bool fourPaths(Matrix cap,int s,int t){
 for(int unit=0;unit<4;unit++){
   int p[MAXN];fill_n(p,n,-1);p[s]=s;
   queue<int> q;q.push(s);
   while(!q.empty()&&p[t]<0){
     int i=q.front();q.pop();
     for(int j=0;j<n;j++)if(p[j]<0&&cap[i][j]>0){p[j]=i;q.push(j);}
   }
   if(p[t]<0)return false;
   for(int j=t;j!=s;j=p[j]){
      int i=p[j];--cap[i][j];++cap[j][i];
   }
 }
 return true;
}
int lengths[16]{},chords[3]{};
void check(int root,const string &path){
 Matrix R=A;
 int size=int(path.size());
 need(size>=4&&size<=n-2&&size%2==0,"cycle length");
 vector<bool> on(n);
 for(int j=0;j<size;j++){
    int v=path[j]-'a',w=path[(j+1)%size]-'a';
    need(0<=v&&v<n&&0<=w&&w<n&&v!=root,"vertex or avoidance");
    need(!on[v]&&R[v][w]==1,"visit or missing edge");
    on[v]=true;R[v][w]=R[w][v]=0;
 }
 vector<int> old;int d=0,ext=0;
 for(int v=0;v<n;v++){
    if(!on[v])old.push_back(v);
    else{
       int p=0;
       for(int w=0;w<n;w++)if(R[v][w]){if(on[w])++p;else ++ext;}
       need(p<=1,"chords share an end");
       d+=p;
    }
 }
 need(ext>=6&&d<=4&&d%2==0,"boundary or chord number");
 // Every on-cycle vertex has an edge to an old vertex. Thus there is
 // no separate cycle of degree-two vertices.
 for(int w:old)if(w!=old.front())
    need(fourPaths(R,old.front(),w),"separating cut");
 // Compute adjacency among the remaining vertices by Boolean elimination,
 // without tracing or ordering the paths of suppression.
 for(int k=0;k<n;k++)if(on[k])
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
       if(i!=j&&R[i][k]&&R[k][j])R[i][j]=1;
 old.erase(remove(old.begin(),old.end(),root),old.end());
 for(int i:old)for(int j:old)if(i<j&&R[i][j])
   for(int k:old)if(j<k&&R[i][k]&&R[j][k])
      for(int l:old)if(k<l)need(!R[i][l]||!R[j][l]||!R[k][l],"four-clique");
 ++lengths[size];++chords[d/2];
}
int main(int argc,char**argv) try {
 need(argc==2,"usage: replay words.txt <input.g6");
 ifstream in(argv[1]);need(bool(in),"certificate file");
 string row;int order=-1,graphs=0,cases=0,roots=0,whole=0;
 while(getline(cin,row)){
    readGraph(row);++graphs;
    if(order<0)order=n;
    need(order==n,"mixed orders");
    vector<int> possible;
    for(int z=0;z<=n;z++){
       bool good=true;
       for(int i=0;i<n&&good;++i)if(i!=z)for(int j=0;j<i&&good;++j)if(j!=z&&A[i][j])
          for(int k=0;k<j;++k)if(k!=z&&A[i][k]&&A[j][k])good=false;
       if(good&&(z<n||n>8))possible.push_back(z);
    }
    if(possible.empty()||!eligible())continue;
    ++cases;
    for(int z:possible){
       string g,word;int r;
       need(bool(in>>g>>r>>word)&&row==g&&r==z,"wrong or missing certificate");
       check(r,word);
       if(z<n)++roots;else ++whole;
    }
 }
 string extra;need(cin.eof()&&order>=8&&!(in>>extra)&&in.eof(),"input or trailing data");
 cout<<order<<" "<<graphs<<" "<<cases<<" "<<roots<<" "<<whole;
 for(int c:chords)cout<<" "<<c;
 for(int k=4;k<=12;k+=2)cout<<" "<<lengths[k];
 cout<<endl;
 return 0;
} catch(exception const& e){cerr<<e.what()<<endl;return 1;}
