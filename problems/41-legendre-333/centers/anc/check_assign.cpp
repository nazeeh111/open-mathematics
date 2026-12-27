// Independent lift check. Use divided moments in the truncated exponential series.
#include <array>
#include <vector>
#include <cassert>
#include <algorithm>
#include <map>
#include <iostream>
#include <bitset>
#include <string>
#include <cstdlib>
#include <cstdint>
#include <ctime>
using namespace std;
using U=uint64_t;
using F=array<int,6>;
using P=array<int,18>;
using R=array<int,19>;
using Mat=array<R,12>;
constexpr P cols[]={
 {7,7,-11,7,-1,-1,1,-7,-1, 7,7,1,-1,-13,1,-1,1,-1},
 {7,7,-11,-1,-7,7,-1,1,-1, 7,1,1,7,-1,-1,1,-13,-1}
};
int mod(int x){int t=x%37;return t<0?t+37:t;}
int inv(int x){for(int j=1;j<37;++j)if(mod(x*j)==1)return j;abort();}
U move_row(U x,int j){
 return ((x<<j)|(x>>(37-j)))&((U(1)<<37)-1);
}
struct Shape{U w;F ac;};
struct Domain{vector<Shape> v[37]; vector<int> ok;};
map<int,Domain> raw;
void readrows(){
 string tag;
 for(int h=0;h<74;++h){
    int wt;U mask;cin>>tag>>wt>>mask;assert(cin&&tag=="row");
    for(int e:{1,-1}){
       U w=e==1?mask:mask^((U(1)<<37)-1);
       int s=0,t=0;
       for(int i=0;i<37;++i){
          int r=1-2*int(w>>i&1);
          s+=r;t+=r*i*i*i;
       }
       assert(s==e*(37-2*wt));
       int q=mod(t*inv(6));auto& d=raw[s];
       if(d.v[q].empty())d.ok.push_back(q);
       F x;
       // Lags 1..6 need not all be distinct modulo signed order-three orbits.
       for(int i=0,z=1;i<6;++i,z=z*2%37)x[i]=37-2*__builtin_popcountll(w^move_row(w,z));
       d.v[q].push_back({w,x});
    }
 }
}
F expseries(int x){
 F v{};v[0]=1;
 for(int i=1;i<=5;++i)v[i]=mod(v[i-1]*x*inv(i));
 return v;
}
Mat fill(int k,P c){
 Mat A{};
 const auto& s=cols[k];
 for(int h=1;h<=4;++h){
    F base{};
    for(int i=0;i<18;++i){
       int j=(i+h)%9+(i/9)*9;
       auto left=expseries(-c[i]),right=expseries(c[j]);
       for(int a=0;a<6;++a)for(int b=0;b+a<6;++b){
          int t=a+b;
          int u=left[a]*right[b];
          if(t<3){
             A[3*(h-1)+t][j]+=s[i]*u;
             A[3*(h-1)+t][i]-=s[j]*u;
          }
          base[t]+=s[i]*s[j]*u;
       }
    }
    for(int t=0;t<3;++t){
       if(t)assert(!mod(base[t]));
       A[3*(h-1)+t][18]=-base[t+3];
    }
 }
 for(auto& r:A)for(auto& x:r)x=mod(x);
 return A;
}
long long valid,expanded,at_zero;
struct Solver{
 int k,id;P c{},labels{},axes{},basis{};
 Mat A;Domain* ds[18];
 U words[18];int best=332;
 void check(int j,F ac){
   if(j<18){
      for(auto& x:ds[j]->v[labels[j]]){
         words[j]=move_row(x.w,c[j]);
         F q=ac;for(int i=0;i<6;++i)q[i]+=x.ac[i];
         check(j+1,q);
      }
      return;
   }
   ++expanded;
   for(int y:ac)if(y!=-2)return;
   ++at_zero;
   int f=0;
   for(int r=0;r<9;++r)for(int d=0;d<37;++d){
      int n=0;
      for(int i=0;i<18;++i)n+=__builtin_popcountll(move_row(words[i],d)^words[(i+r)%9+i/9*9]);
      f+=(n!=((r||d)?334:0));
   }
   best=min(best,f);
   cout<<"test "<<k<<' '<<id<<' '<<f;
   for(U w:words)cout<<' '<<w;
   cout<<"\n";if(!f){cout.flush();exit(10);}
 }
 void echelon(){
    int t=0,d=0;
    // Change the pivot order, with 24-choice columns first.
    for(int z:{24,13,12})for(int j=17;j>=0;j--){
        int i=7*j%18;
        if(int(ds[i]->ok.size())!=z)continue;
        int s=t;while(s<12&&!A[s][i])++s;
        if(s==12){basis[d++]=i;continue;}
        swap(A[s],A[t]);
        int r=inv(A[t][i]);
        for(auto& y:A[t])y=y*r%37;
        for(int j=0;j<12;++j)if(j!=t){
           int u=A[j][i];
           for(int h=0;h<19;++h)A[j][h]=mod(A[j][h]-u*A[t][h]);
        }
        axes[t++]=i;
    }
    assert(t==12&&d==6);
 }
 using B=bitset<624>;
 B table[12][37];
 vector<array<int,2>> last;
 void build(){
    for(int a:ds[basis[4]]->ok)for(int b:ds[basis[5]]->ok){
       int i=last.size();last.push_back({a,b});
       for(int t=0;t<12;++t){
          int x=a*A[t][basis[4]]+b*A[t][basis[5]];
          for(auto y:ds[axes[t]]->ok)table[t][(x+y)%37].set(i);
       }
    }
 }
 void go(int j,array<int,12> need){
    if(j<4){
       int q=basis[j];
       for(int x:ds[q]->ok){
          array<int,12> r=need;
          for(int i=0;i<12;i++)r[i]-=x*A[i][q];
          labels[q]=x;go(j+1,r);
       }
       return;
    }
    B possible=table[0][mod(need[0])];
    for(int t=1;t<12;++t){
       possible&=table[t][mod(need[t])];
       if(possible.none())return;
    }
    for(int i=0;i<int(last.size());++i)if(possible.test(i)){
       ++valid;
       for(int h=0;h<2;h++)labels[basis[4+h]]=last[i][h];
       for(int t=0;t<12;++t){
          int x=need[t]-A[t][basis[4]]*last[i][0]-A[t][basis[5]]*last[i][1];
          labels[axes[t]]=mod(x);
       }
       for(int i=0;i<18;++i)assert(!ds[i]->v[labels[i]].empty());
       check(0,{});
    }
 }
 void solve(){
    for(int j=0;j<18;++j)ds[j]=&raw[cols[k][j]];
    A=fill(k,c);echelon();build();
    array<int,12> need{};for(int t=0;t<12;t++)need[t]=A[t][18];
    go(0,need);
 }
};
int main(){
 readrows();string tag;int n=0,id=-1;
 while(cin>>tag){
    Solver S;int u;cin>>S.k>>u;assert(tag=="center"&&0<=S.k&&S.k<2);
    S.id=++id;
    for(auto& x:S.c)cin>>x;
    if(S.c==P{})continue;
    valid=expanded=at_zero=0;
    S.solve();
    cout<<"case "<<S.k<<' '<<id<<' '<<valid<<' '<<expanded<<' '<<at_zero<<"\n";
    ++n;
 }
 cerr<<"count "<<n<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
