#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=__int128;
constexpr int K=1800, M=40, P=2070, R=4*M, W=2*R+1;
constexpr long long S=1000000000LL;
using Level=array<array<long long,W>,5>;
void check(bool value){if(!value)throw runtime_error("failure");}
int main(){
  ifstream hh("../h.txt");
  vector<Z> r(P+1);
  long long temp;
  for(int l=0;l<=P;++l){
    check(bool(hh>>temp)&&temp>=0&&temp<2*S);
    r[l]=Z(180)*K*60*temp;
    if (l) check(r[l]>=r[l-1]);
  }
  check(!(hh>>temp));
  // Recompute the envelope by taking the largest secant over all future indices.
  vector<int> vs{0};
  while(vs.back()!=P){
    int l=vs.back(), u=l+1;
    for(int q=u+1;q<=P;q++)
      if((r[q]-r[l])*(u-l)>=(r[u]-r[l])*(q-l))u=q;
    for(int q=l+1;q<=u;++q)check((r[q]-r[l])*(u-l)<=(r[u]-r[l])*(q-l));
    if(vs.size()>1){int p=vs[vs.size()-2];check((r[l]-r[p])*(u-l)>(r[u]-r[l])*(l-p));}
    vs.push_back(u);
  }
  auto supremum=[&](Z a){
    int l=0,u=vs.size()-1;
    while(l<u){
      int t=(l+u)/2;
      if(r[vs[t]]-a*vs[t]>=r[vs[t+1]]-a*vs[t+1]) u=t;
      else l=t+1;
    }
    return r[vs[l]]-a*vs[l];
  };
  Level old, cur;
  long long tests=0, cells=0, minGap=1000*S;
  Z minres=Z(1)<<100;
  for(int i=0;i<=K;++i){
    for(auto& row:cur)for(auto& val:row)check(bool(cin>>val)&&val>=-4*S&&val<=1000*S);
    for(int x=0;x<W;++x){
      check(cur[0][x]==0);
      for(int j=1;j<=4;++j){
        Z phi=max((x-R)*(S/M),-j*S);
        if(!i)check(cur[j][x]==phi);
        if(i<=j)check(Z(K)*(cur[j][x]-phi)>=Z(i)*(r[P]/(180*K)+27*S));
        minGap=min(minGap,cur[j][x]-cur[j-1][x]);
        check(cur[j][x]-cur[j-1][x]>=-2*S);
        if(!i)continue;
        ++cells;
        Z step=cur[j][x]-old[j][x];
        for(int t=i-1;t<=i;++t){
          auto& a=t==i?cur:old;
          auto sample=[&](int row,int x)->Z{
            if(x<0)return a[row][0];
            if(x>=W)return Z(a[row][W-1])+(row?S/M:0);
            return a[row][x];
          };
          auto slope=[&](int row,int y){return M*(sample(row,y+1)-sample(row,y));};
          for(int y=x-1;y<=x;++y)for(int v=x-1;v<=x;++v){
            Z w=slope(j,y), wp=slope(j-1,v), D=sample(j,x)-sample(j-1,x);
            check(w>=0&&wp>=0&&w<=S&&wp<=S);
            Z L=max({Z(0),(j+6)*(w-wp),31*(wp-w)});
            Z c=Z(180)*K*(K*step-(2-j)*w);
            Z d=2*K*D-(K-2*max(t-1,0))*w-2*L;
            Z gap=c-supremum(d);
            minres=min(minres,gap);
            check(gap>=0);
            ++tests;
          }
        }
      }
    }
    old=cur;
  }
  check(!(cin>>temp));
  auto root=cur[4][R], slope=M*(cur[4][R+1]-root);
  check(root<59984012000LL&&slope<=305000000LL);
  cout<<"root "<<root<<"  slope "<<slope<<"  vertices "<<vs.size()<<"  min row diff "<<minGap<<"  cells "<<cells<<"  endpoint/slope tests "<<tests<<"  min raw slack "<<(long long)minres<<endl;
}
