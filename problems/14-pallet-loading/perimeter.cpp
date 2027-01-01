// C++17. Verify all three perimeter inequalities for arbitrary strip lengths.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Please enable assertions
#endif
using namespace std;
using Row=vector<int>;
using Cells=uint64_t;
const int Inf=1000000;
int pop(int x){return x?1+pop(x&(x-1)):0;}

struct Strip {
  int r,z,t,n;
  vector<Row> ord,previous,following;
  map<Row,int> index;
  Row mask,v;
  vector<vector<Cells>> valid;
  Strip(int length,int slope):r(length),z(1<<r),t(slope),v(z) {
    for(int m=0;m<z;m++)
      for(int j=0;j<r;j++)v[m]|=(pop(m% (1<<j))%2)<<j;
    ord.push_back({});
    for(int i=1;i<z;i*=2){
      int size=int(ord.size());
      for(int l=0;l<size;l++){
        Row w=ord[l];
        for(int j=0;j<=int(w.size());j++){
          Row u=w;
          u.insert(u.begin()+j,i);
          ord.push_back(u);
          if(j<int(w.size())){
            u=w;u[j]|=i;
            ord.push_back(u);
          }
        }
      }
    }
    n=int(ord.size());
    for(int j=0;j<n;j++){
      index[ord[j]]=j;
      mask.push_back(accumulate(ord[j].begin(),ord[j].end(),0));
    }
    assert(int(index.size())==n);
  }

  // One cut. Store all possible orders of starts, for each order of ends.
  void join(int i,int tail,int A,int B,int seen,Row& next,Row& tag) {
    if(!A && B==seen){
      int k=index.at(next);
      if(tag[k]!=i){previous[k].push_back(i);tag[k]=i;}
      return;
    }
    for(int rm=0;rm<=int(A!=0);rm++){
      int x=rm?A^ord[i][tail]:A;
      int pool=B&~(seen|x);
      for(int a=pool;;a=(a-1)&pool){
        int y=seen|a;
        if(rm||a){
          int p=v[x|y];
          if(!((p^v[mask[i]])&x) && !((p^v[B])&y)){
            if(a)next.push_back(a);
            join(i,tail+rm,x,B,y,next,tag);
            if(a)next.pop_back();
          }
        }
        if(!a)break;
      }
    }
  }
  bool levels(int a,int b,int h){
    int old[2],now[2],m[2]={a,b};
    for(int j=0;j<r;j++){
      for(int k=0;k<2;k++){
        if(!((m[k]>>j)&1)){now[k]=1000;continue;}
        if(!j){now[k]=1;continue;}
        int f=(v[m[k]]>>j)&1;
        int u=old[k];
        if(((h>>j)^(h>>(j-1)))&1)u=min(u,old[1-k]);
        int l=u-f;
        if((l+j+f)%2)l--;
        if(l<0)return false;
        now[k]=l+1-f;
      }
      copy(now,now+2,old);
    }
    return true;
  }
  void prepare(){
    previous.resize(n);
    Row tag(n,-1),path;
    for(int i=0;i<n;i++)for(int b=0;b<z;b++)
      join(i,0,mask[i],b,0,path,tag);
    valid.assign(z,vector<Cells>(z));
    for(int a=0;a<z;a++)for(int b=0;b<z;b++)
      for(int h=0;h<z;h++)if(levels(a,b,h))valid[a][b]|=Cells(1)<<h;

    // Separate consecutive starts by either one unit or two.
    // Relative lengths of the blocks are zero and one.
    following.resize(n*z);
    long pairs=0;
    for(int i=0;i<n;i++){
      int l=int(ord[i].size());
      pairs+=long(previous[i].size());
      for(int h=0;h<z;h++){
        Row &out=following[z*i+h];
        for(int s=0;s<(1<<max(0,l-1));s++){
          int group[12]={},x=0;
          for(int j=0;j<l;j++){
            group[x]|=ord[i][j]&~h;
            group[x+1]|=ord[i][j]&h;
            x+=1+((s>>j)&1);
          }
          Row q;
          for(int f:group)if(f)q.push_back(f);
          int a=index.at(q);
          if(find(out.begin(),out.end(),a)==out.end())out.push_back(a);
        }
      }
    }
    cout<<r<<" rows, "<<n<<" orders, "<<pairs<<" pairs"<<endl;
  }

  Row step(const Row& d,bool half,bool wall){
    Row ans(n*z,Inf);
    for(int i=0;i<n;i++){
      int b=mask[i];
      int best[64];fill(best,best+z,Inf);
      for(int j:previous[i]){
        Cells hset=valid[mask[j]][b];
        const int* p=&d[j*z];
        for(int h=0;h<z;h++)if((hset>>h)&1)best[h]=min(best[h],p[h]);
      }
      for(int h=0;h<z;h++)if(best[h]!=Inf){
        int c=r-pop(b)+2*pop((h^v[b])&b);
        int w=best[h]+(half?5:10)*c-t;
        for(int k:following[i*z+h])if(!wall||ord[k].size()<=1){
          auto& f=ans[k*z+(h^b)];f=min(f,w);
        }
      }
    }
    return ans;
  }
  int run(){
    prepare();
    Row d(n*z,Inf);d[0]=0;
    for(int i=0;i<r;i++)d=step(d,true,i==0);
    int turns=0;
    for(;;){
      auto e=step(d,false,false);
      bool changed=false;
      for(int i=0;i<n*z;i++)if(e[i]<d[i]){
        d[i]=e[i];changed=true;
      }
      if(!changed)break;
      assert(++turns<100);
    }
    for(int i=0;i<r;i++)d=step(d,true,i==r-1);
    int result=Inf;
    for(int i=0;i<n;i++)result=min(result,d[i*z+z-1]);
    cout<<"stable after "<<turns<<", terminal bound "<<result<<endl;
    return result;
  }
};
int main(){
  assert(Strip(4,22).run()==-94);
  assert(Strip(5,24).run()==-126);
  assert(Strip(6,25).run()==-145);
}

