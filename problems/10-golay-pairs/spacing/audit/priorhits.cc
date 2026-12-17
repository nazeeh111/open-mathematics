#include "range.h"
// Optional receipt accounting. For a discarded direction the production
// completion counter includes all completions encountered before its first
// low witness. Walk the same prefix ordering on just those discarded cases,
// maintaining the entire pending product tail after each coefficient.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
using namespace std;
struct Counter {
  string p,q;
  int f;
  long long earlier=0;
  using Tail=array<int,CAP>;
  bool descend(int i,int weight,const Tail& A,const Tail& B){
    for(int u:{0,1,4}){
      int t=(u+5-(A[i]%5))%5;
      int v=(B[i]+t)%5;
      if(v==2||v==3)continue;
      int w=weight+bool(u)+bool(v);
      Tail a=A,b=B;
      for(int j=1;j<=f;j++){
        a[i+j]+=(p[j]-'0')*t%5;
        b[i+j]+=(q[j]-'0')*t%5;
      }
      if(t==2||t==3){
        bool valid=true;
        int finish=w;
        for(int j=1;j<=f;j++){
          int x=a[i+j]%5,y=b[i+j]%5;
          if(x==2||x==3||y==2||y==3){valid=false;break;}
          finish+=bool(x)+bool(y);
        }
        if(valid){
          assert(finish%5==0);
          if(finish<15)return true;
          ++earlier;
        }
      }
      if(i+f<CAP-1&&descend(i+1,w,a,b))return true;
    }
    return false;
  }
  long long check(){
    if(f==1)return 0;
    Tail a{},b{};
    for(int j=1;j<=f;j++){a[j]=p[j]-'0';b[j]=q[j]-'0';}
    assert(descend(1,2,a,b));
    return earlier;
  }
};
int main(){
  ifstream file("catalog.txt");assert(file);
  string p,q,s,rest;
  long long valid=0,prior=0;
  int dirs=0,discarded=0;
  while(file>>p>>q>>s){
    ++dirs;
    if(s=="pass"){
      long long hits;file>>hits;valid+=hits;
    }else{
      assert(s=="low");++discarded;
      Counter c{p,q,int(p.size())-1};
      prior+=c.check();
    }
    getline(file,rest);
  }
  assert(file.eof());
  cout<<"directions "<<dirs<<" discarded "<<discarded<<" retained_completions "<<valid<<" earlier_completions "<<prior<<" aggregate "<<valid+prior<<endl;
}
