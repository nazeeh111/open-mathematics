#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>
#include <vector>
#include <fstream>
using namespace std;
using B=uint64_t;
constexpr int Z=30;
constexpr B zero=B(1)<<Z;
constexpr B mask=(zero<<31)-1;
B neg(B s) {
  B a=0;
  while(s) {a|=B(1)<<(60-__builtin_ctzll(s));s&=s-1;}
  return a;
}
B cells[32][32];
bool mark(char c){return c=='N'||c=='S';}
bool table(const string& s) {
  int n=s.size(),h[32]={};
  for(int i=0;i<n;i++) h[i+1]=h[i]+!mark(s[i]);
  for(int i=n-1;i>=0;--i)for(int j=i+1;j<=n;++j){
    auto &v=cells[i][j];v=0;
    if((h[i]^h[j])%2==0) continue;
    if(j==i+1){if(s[i]=='C') v=zero;continue;}
    bool a=h[i]%2==0;
    char x=s[a?i:j-1],y=s[a?j-1:i];
    if(mark(y)){
      B t=a?cells[i][j-1]:cells[i+1][j];
      v|=i==0?(t?zero:0):(y=='N'?t<<1:t>>1);
      if(x==y)v|=cells[i+1][j-1]&zero;
    }
    if(i==1&&mark(x)&&cells[i][j-1])v|=zero;
    for(int k=i+1;k<j;k++){
      if(s[k]=='R'&&k<j-1){
        B l=cells[i][k],r=cells[k+1][j];
        if(!a)swap(l,r);
        if(r&zero)v|=l;
      }
      if(x=='R'){
        B l=a?cells[i+1][k]:cells[i][k],r=a?cells[k][j]:cells[k][j-1];
        if(l&&r&&(l&neg(r)))v|=zero;
      }
      if(y=='R'){
        B l=a?cells[i][k]:cells[k][j],r=a?cells[k][j-1]:cells[i+1][k];
        if(r&zero)v|=l;
      }
    }
    v&=mask;
    if(i==1&&v)v=mask;
  }
  return cells[0][n]&zero;
}
bool tabulate(string w){
  string a="R";bool d=true;
  for(char c:w)if(mark(c))a+=c;else{a+=((c=='E')==d?'C':'R');d=!d;}
  a+='R';
  for(int i=int(w.size());i>0;i--)a+=mark(a[i])?a[i]:(a[i]=='C'?'R':'C');
  d=true;
  for(unsigned k=0;k<a.size();k++) {
    if(a[k]=='R'&&d&&table("CC"+a.substr(k+1)+a.substr(0,k)))return true;
    if(!mark(a[k]))d=!d;
  }
  return false;
}
int main(int argc,char** argv){
 if(argc!=3)return 2;
 int n=atoi(argv[1]); if(n<2||n>12)return 2;
 ifstream f(argv[2]);if(!f)return 2;
 int count=1<<(2*(n-1));
 vector<bool> good(count,false);
 string w;string alpha="ENSW";int m=0;
 while(f>>w){
  if(w.size()!=unsigned(n-1))return 2;
  int x=0;for(char c:w){auto y=alpha.find(c);if(y>=4)return 2;x=4*x+y;}
  if(good[x])return 2;good[x]=true;m++;
 }
 for(int q=0;q<count;q++){
   w="";for(int i=n-2;i>=0;i--)w+=alpha[(q>>(2*i))&3];
   if(tabulate(w)!=good[q]){cerr<<w<<" true value "<<good[q]<<endl;return 1;}
 }
 cout<<n<<" "<<m<<" positive of "<<count<<", all decisions agree"<<endl;
}
