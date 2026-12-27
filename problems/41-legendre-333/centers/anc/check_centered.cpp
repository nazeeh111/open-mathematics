// Power classes of order-three rows, and a test for independent centers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,37>;
using T=array<int,3>;
constexpr U full=(U(1)<<37)-1;
constexpr int profiles[2][6][3]={
 {{7,7,1},{7,-1,-7},{-11,-1,-1},{7,-1,-1},{7,-13,1},{1,1,-1}},
 {{7,-1,-1},{7,-7,1},{-11,7,-1},{7,7,1},{1,-1,-13},{1,-1,-1}}
};
U rotate37(U v,int k){return ((v>>k)|(v<<(37-k)))&full;}
int dot(U a,U b){return 37-2*__builtin_popcountll(a^b);}
A ac(U v){A a;for(int s=0;s<37;++s)a[s]=dot(v,rotate37(v,s));return a;}
int mod(int j){return (j+111)%37;}
struct Row{U word;int code,s,kind;};
vector<Row> row;
map<int,vector<int>> allowed;
vector<A> kinds;
int type(U v){A x=ac(v);int k=find(kinds.begin(),kinds.end(),x)-kinds.begin();
 if(k==(int)kinds.size())kinds.push_back(x);
 return k;
}
void build(){
 int chi[37]={},ord[37]={};ord[0]=12;
 for(int x=1;x<37;++x)chi[(x*x)%37]=1;
 for(int x=1;x<37;++x)if(!chi[x])chi[x]=-1;
 for(int h=0,x=1;h<36;++h,x=x*2%37)ord[x]=h%12;
 for(int v=0;v<37;++v)for(int z:{-1,1}){
    U mask=0;
    for(int j=0;j<37;++j){
       int c=chi[(j*j*j+v)%37];
       if((c?c:z)>0)mask|=U(1)<<j;
    }
    type(mask);
 }
 assert(kinds.size()==26);
 for(int l=0;l<8192;++l){
    U x=0;
    for(int j=0;j<37;++j)if((l>>ord[j])&1)x|=U(1)<<j;
    A v=ac(x);
    for(int k=0;k<26;++k)if(v==kinds[k]){
       int s=2*__builtin_popcountll(x)-37;
       allowed[s].push_back(row.size());row.push_back({x,l,s,k});
    }
 }
 assert(row.size()==148&&allowed.size()==8);
}
// Second enumeration. Normalize the unique row sum of absolute value eleven, classify
// triples by multisets of full powers and keep all their permutations.
using K=array<int,3>;
using M=array<int,9>;
using V=array<int,6>;
using Id=unsigned char;
struct Block{U h;Id a,b,c;};
using Pool=map<K,vector<Block>>;
Pool terms[2][6];
int firstclass=-1;
set<int> anchor;
U target=0;
int translate_code(int i,int z){
 U x=row[i].word,y=0;
 for(int j=0;j<37;++j)y|=((x>>(j*z%37))&1)<<j;
 for(auto p:row)if(y==p.word)return p.code;
 abort();
}
void make(){
 build();
 for(int x:allowed[-11]){
    int c=row[x].code;
    for(int u=1;u<37;++u)c=min(c,translate_code(x,u));
    if(c==row[x].code)anchor.insert(x);
 }
 assert(anchor.size()==2);
 // Normalize both decimation orbits to a common power.
 firstclass=row[*anchor.begin()].kind;
 set<int> fixed;
 for(int x:anchor){
    int h=9999,p=-1;
    for(int u=1;u<37;++u){
       int c=translate_code(x,u);
       for(int r:allowed[-11])if(row[r].code==c&&row[r].kind==firstclass&&c<h)h=c,p=r;
    }
    assert(p>=0);fixed.insert(p);
 }
 assert(fixed.size()==2);anchor=fixed;
 U vals[148][148]={};U w=1819262573;
 for(int j=0;j<37;++j){
    w=w*6364136223846793005ULL+1442695040888963407ULL;
    U h=w^(w>>26);target-=2*h;
    for(int x=0;x<148;x++)for(int y=0;y<148;y++)vals[x][y]+=h*dot(row[x].word,rotate37(row[y].word,j));
 }
 for(int k=0;k<2;++k)for(int t=0;t<6;++t){
    auto f=profiles[k][t];
    for(int x:allowed[f[0]])for(int y:allowed[f[1]])for(int z:allowed[f[2]]){
       if(f[0]==-11&&!anchor.count(x))continue;
       assert(f[1]!=-11&&f[2]!=-11);
       K key={row[x].kind,row[y].kind,row[z].kind};sort(key.begin(),key.end());
       terms[k][t][key].push_back({vals[x][y]+vals[y][z]+vals[z][x],Id(x),Id(y),Id(z)});
    }
 }
}
using Lists=map<V,vector<M>>;
void hist(int side,int j,M& m,Lists& out){
 if(j==9){
    V v{};
    for(int g:m)for(int h=0;h<6;++h)v[h]+=kinds[g][(1<<h)%37];
    if(side)for(int& x:v)x=-2-x;
    M c=m;sort(c.begin(),c.end());out[v].push_back(c);return;
 }
 if(!side&&j==8){m[8]=firstclass;hist(side,j+1,m,out);return;}
 int n=side?6:4,s=j<n?1:j<8?7:13;
 set<int> used;
 for(int x:allowed[s]){
    int k=row[x].kind;
    if(j&&j!=n&&j!=8&&m[j-1]>k)continue;
    if(!used.insert(k).second)continue;
    m[j]=k;hist(side,j+1,m,out);
 }
}
struct Split{K a,b,c;};
vector<Split> splits;
void gen(int i,Split& s,int a,int b,int c){
 if(i==9){splits.push_back(s);return;}
 if(a<3){s.a[a]=i;gen(i+1,s,a+1,b,c);}
 if(b<3){s.b[b]=i;gen(i+1,s,a,b+1,c);}
 if(c<3){s.c[c]=i;gen(i+1,s,a,b,c+1);}
}
struct Combo {const vector<Block>* x;const vector<Block>* y;const vector<Block>* z;};
struct Side{vector<Combo> sets;size_t n=0;};
Side groups(int k,int t,M m){
 Side a;
 set<M> seen;
 for(auto& s:splits){
    K b={m[s.a[0]],m[s.a[1]],m[s.a[2]]};
    auto i=terms[k][t].find(b);
    if(i==terms[k][t].end())continue;
    K c={m[s.b[0]],m[s.b[1]],m[s.b[2]]};
    auto j=terms[k][t+1].find(c);
    if(j==terms[k][t+1].end())continue;
    K d={m[s.c[0]],m[s.c[1]],m[s.c[2]]};
    auto l=terms[k][t+2].find(d);
    if(l==terms[k][t+2].end())continue;
    if(!seen.insert({b[0],b[1],b[2],c[0],c[1],c[2],d[0],d[1],d[2]}).second)continue;
    a.sets.push_back({&i->second,&j->second,&l->second});
    a.n+=i->second.size()*j->second.size()*l->second.size();
 }
 assert(a.n>0);return a;
}
template<class Emit>void visit(const Side& parts,Emit f){
 for(auto p:parts.sets)for(auto& a:*p.x)for(auto& b:*p.y){
    U v=a.h+b.h;
    for(auto& c:*p.z)f(v+c.h,a,b,c);
 }
}
using Label=array<Id,9>;
Label label(const Block& a,const Block& b,const Block& c){
 return {a.a,b.a,c.a,a.b,b.b,c.b,a.c,b.c,c.c};
}
int hits;
void test(Label a,Label b){
 for(int d=0;d<37;++d){
   int u=0,v=0;
   for(auto z:{a,b})for(int i=0;i<9;++i){
      U x=row[z[i]].word,y=row[z[(i+3)%9]].word;
      u+=dot(x,rotate37(y,d));v+=dot(x,rotate37(x,d));
   }
   assert(v==(d?-2:666));
   if(u!=-2)return;
 }
 ++hits;
 cout<<"pair";
 for(auto z:{a,b})for(int x:z)cout<<' '<<row[x].code;
 cout<<"\n";
}
struct Record{U h;Label l;int next;};
void compare(const Side& a,const Side& b){
 bool flip=a.n>b.n;
 size_t n=min(a.n,b.n);
 int m=1;while(m<2*int(n))m<<=1;
 vector<int> idx(m,-1);
 vector<U> bits(m);
 vector<Record> D;D.reserve(n);
 visit(flip?b:a,[&](U h,const Block& x,const Block& y,const Block& z){
    U v=target-h;
    int& i=idx[(v>>38)&(m-1)];
    bits[(v>>10)&(m-1)]|=U(1)<<(v>>4&63);
    D.push_back({v,label(x,y,z),i});i=D.size()-1;
 });
 assert(D.size()==n);
 visit(flip?a:b,[&](U h,const Block& x,const Block& y,const Block& z){
    if(!(bits[(h>>10)&(m-1)]>>(h>>4&63)&1))return;
    for(int i=idx[(h>>38)&(m-1)];i>=0;i=D[i].next)if(D[i].h==h){
       auto l=label(x,y,z);
       if(flip)test(l,D[i].l);else test(D[i].l,l);
    }
 });
}
int main(int argc,char** argv){
 assert(argc==4);int k=atoi(argv[1]),start=atoi(argv[2]),end=atoi(argv[3]);
 make();Split s{};gen(0,s,0,0,0);
 assert(splits.size()==1680);
 Lists l,r;M m{};
 hist(0,0,m,l);hist(1,0,m,r);
 int links=0;U na=0,nb=0;
 for(auto& d:l){
    auto i=r.find(d.first);
    if(i==r.end())continue;
    for(auto& x:d.second)for(auto& y:i->second){
       if(links>=start&&links<end){
          Side a=groups(k,0,x),b=groups(k,3,y);compare(a,b);
          na+=a.n;nb+=b.n;
       }
       ++links;
    }
 }
 assert(links==28836&&start>=0&&end<=links);
 cout<<"done "<<k<<' '<<start<<' '<<end<<' '<<na<<' '<<nb<<' '<<hits<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
