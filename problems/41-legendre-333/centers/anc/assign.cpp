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

#include <string>
using Ten=array<int,18>;
using Bit=uint64_t;
int divi[37];
constexpr int cube[6]={0,0,0,1,4,10};
int rem(int a){return (a%37+37)%37;}
void prepare(){
 build();
 for(int i=1;i<37;i++)for(int j=1;j<37;j++)if(i*j%37==1)divi[i]=j;
}
using V6=array<int,6>;
struct Choice{int a;U shifted;V6 v;};
struct Q{Ten a{};int d=0;};
struct Run{
 int k;Ten s{},center{},piv{},freepos{},tt{};
 int rank=0;
 Q eq[12]{};
 vector<Choice> code[18][37];vector<int> dom[18];
 int good[18][37]{};
 U scanned=0,third=0,placed=0,first=0,last=0;
 U word[18]{};
 int right(int i,int r){return i/9*9+(i+r)%9;}
 void setup(){
    for(int j=0;j<18;j++){
       assert(0<=center[j]&&center[j]<37);
       int a=s[j]=profiles[k][j/9*3+j%3][j%9/3];
       for(int y:allowed[a]){
          int t=0;
          auto p=row[y].word;
          for(int i=0;i<37;++i)t+=i*i*i*(2*int(p>>i&1)-1);
          t=rem(t*divi[rem(a)]);
          V6 v;
          for(int h=0;h<6;++h)v[h]=kinds[row[y].kind][1<<h];
          code[j][t].push_back({y,rotate37(p,mod(-center[j])),v});
          if(!good[j][t]++)dom[j].push_back(t);
       }
       assert(dom[j].size()==(abs(a)==1?13:abs(a)==7?24:12));
    }
 }
 bool eliminate(){
    for(int r=1;r<=4;r++){
       for(int q=1;q<=5;q++){
          Q x;
          for(int i=0;i<18;i++){
             int j=right(i,r),delta=rem(center[j]-center[i]);
             int w=s[i]*s[j],h=w;
             for(int a=0;a<q;a++){
                if(a==q-3){x.a[i]-=cube[q]*h;x.a[j]+=cube[q]*h;}
                h=rem(h*delta);
             }
             x.d-=h;
          }
          if(q<=2)assert(rem(x.d)==0);
          else{
             for(int& h:x.a)h=rem(h);
             x.d=rem(x.d);eq[3*r+q-6]=x;
          }
       }
    }
    Ten order; iota(order.begin(),order.end(),0);
    stable_sort(order.begin(),order.end(),[&](int i,int j){return dom[i].size()>dom[j].size();});
    int nf=0;
    for(int i:order){
       int l=rank;while(l<12&&!eq[l].a[i])++l;
       if(l==12){freepos[nf++]=i;continue;}
       swap(eq[l],eq[rank]);
       Q& r=eq[rank];
       int u=divi[r.a[i]];
       for(int& t:r.a)t=t*u%37;
       r.d=r.d*u%37;
       for(int h=0;h<12;h++)if(h!=rank){
          auto& y=eq[h];
          int v=y.a[i];
          for(int z=0;z<18;z++)y.a[z]=rem(y.a[z]-v*r.a[z]);
          y.d=rem(y.d-v*r.d);
       }
       piv[rank++]=i;
    }
    for(int i=rank;i<12;++i){
       for(int x:eq[i].a)assert(x==0);
       if(eq[i].d)return false;
    }
    return true;
 }
 void emit(int j,V6 total){
    if(j<18){
       for(auto& w:code[j][tt[j]]){
           V6 a=total;
           for(int h=0;h<6;++h)a[h]+=w.v[h];
           word[j]=w.shifted;
           emit(j+1,a);
       }
       return;
    }
    ++placed;
    for(int w:total)if(w!=-2)return;
    ++first;
    int wrong=0;
    for(int r=0;r<9;r++)for(int d=0;d<37;d++){
       int v=0;
       for(int i=0;i<18;i++)v+=dot(word[i],rotate37(word[right(i,r)],d));
       if(!r)assert(v==(d?-2:666));
       if(v!=((r||d)?-2:666))++wrong;
    }
    cout<<(wrong?"test ":"solution ")<<k<<' '<<wrong;
    for(int i=0;i<18;i++)cout<<' '<<(word[i]^full);
    cout<<"\n";
    if(!wrong){cout.flush();exit(10);}
 }
 void solution(){
    for(int i=0;i<rank;i++){
       int v=eq[i].d;
       for(int j=0;j<18-rank;j++){
           int t=freepos[j];v-=tt[t]*eq[i].a[t];
       }
       tt[piv[i]]=rem(v);
       assert(good[piv[i]][rem(v)]);
    }
    ++third;emit(0,{});
 }
 struct Sub {array<int,12> term;T val;};
 vector<Sub> lower;
 static constexpr int cap=216;
 Bit bits[12][37][cap];int n;
 void base(){
    for(int i:dom[freepos[0]])for(int j:dom[freepos[1]])for(int k:dom[freepos[2]]){
       Sub s{};s.val={i,j,k};
       for(int l=0;l<rank;l++)for(int g=0;g<3;g++)s.term[l]+=s.val[g]*eq[l].a[freepos[g]];
       lower.push_back(s);
    }
    n=(lower.size()+63)/64;
    assert(n<=cap);
    for(int i=0;i<rank;i++){
       Bit by_sum[37][cap];
       for(auto& a:by_sum)fill(a,a+n,0);
       for(int t=0;t<int(lower.size());++t)by_sum[rem(lower[t].term[i])][t>>6]|=Bit(1)<<(t&63);
       for(int j=0;j<37;++j){
          auto& v=bits[i][j];
          fill(v,v+n,0);
          for(int a:dom[piv[i]]){
             auto w=by_sum[rem(j-a)];
             for(int h=0;h<n;++h)v[h]|=w[h];
          }
       }
    }
 }
 void search(int u,array<int,12> b){
    if(u<18-rank){
       int k=freepos[u];
       for(int q:dom[k]){
          tt[k]=q;auto v=b;
          for(int j=0;j<rank;++j)v[j]-=q*eq[j].a[k];
          search(u+1,v);
       }
       return;
    }
    scanned+=lower.size();const Bit* ptr[12];
    for(int j=0;j<rank;++j)ptr[j]=bits[j][rem(b[j])];
    for(int j=0;j<n;j++){
       Bit v=ptr[0][j]&ptr[1][j]&ptr[2][j]&ptr[3][j];
       for(int r=4;r<rank&&v;++r)v&=ptr[r][j];
       while(v){
          int t=64*j+__builtin_ctzll(v);v&=v-1;
          for(int h=0;h<3;h++)tt[freepos[h]]=lower[t].val[h];
          solution();
       }
    }
 }
 void go(int id,int cutoff){
    setup();
    if(!eliminate()){cout<<"inconsistent "<<k<<' '<<id<<' '<<rank<<"\n";return;}
    U count=1;for(int i=0;i<18-rank;++i)count*=dom[freepos[i]].size();
    if(rank<cutoff||rank<4){
       cout<<"low "<<k<<' '<<id<<' '<<rank<<' '<<count<<"\n";return;
    }
    array<int,12> b{};for(int i=0;i<rank;++i)b[i]=eq[i].d;
    base();search(3,b);
    assert(scanned==count);
    cout<<"case "<<k<<' '<<id<<' '<<rank<<' '<<scanned<<' '<<third<<' '<<placed<<' '<<first<<' '<<last<<"\n";
 }
};
int main(int argc,char**argv){
 prepare();int cutoff=argc>1?atoi(argv[1]):12;
 int start=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):2000000;
 string key;int id=-1;
 while(cin>>key){
    assert(key=="center");int k,n;cin>>k>>n;Run a;a.k=k;
    for(int& x:a.center)cin>>x;assert(cin);
    ++id;if(id<start||id>=end)continue;
    assert(k>=0&&k<2);
    if(a.center==Ten{}){cout<<"earlier "<<k<<' '<<id<<"\n";continue;}
    a.go(id,cutoff);
 }
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
