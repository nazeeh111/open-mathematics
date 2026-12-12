// Signs on nonconstant triples. H_h acts on these triples, h = 6 or 9.
// Input: h, the six Eisenstein sums on orbit representatives, then all
// admissible ordered three-class totals and the missing central sign.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint32_t;
using Col=array<int,37>;
using Goal=array<int,7>;
static int h,m,d0,L,zmax,pow3[14],index37[37],steps[6];
static int center[]={1,1,-1,0,1,1};
static int goals[6][2];
static vector<Goal> target;
static void need(bool b){if(!b){cerr<<"invalid mask search\n";abort();}}
static int tr(int a){int r=a%3;return r<0?r+3:r;}
static U neg(U x){return (x>>32)|(x<<32);}
static U add3(U x,U y){U t=x^y;return (t&~neg(t))|neg(x&y);}
static U unit(int i,int v){int t=tr(v);return t?(U(1)<<(i+(t==2?32:0))):0;}
static int digit(U v,int i){return int((v>>i)&1)+2*int((v>>(32+i))&1);}
static W tern[4096];
static int number(U v){return tern[v&4095]+2*tern[(v>>32)&4095];}

struct Row{
 int zeros=0;
 bool canonical=true;
 U fit[3]={},allow=0;
 U base=0,own[6]={},prev[6]={},next[6]={};
 Col x{};
 string word;
};
static vector<Row> rows[6];
static vector<U> interact[6];
static bool feasible(const Col& x,int j,int u,int v){
 if(j==m)return !u&&!v;
 int s=x[steps[j]];
 if(!s)return feasible(x,j+1,u,v);
 return feasible(x,j+1,u-s,v)||feasible(x,j+1,u,v-s)||feasible(x,j+1,u+s,v+s);
}
static void prepare(int t){
 for(int id=0;id<pow3[m];id++){
    Row r;
    int u=id,sum=0;
    for(int i=0;i<m;i++){
       int v=u%3-1;u/=3;sum+=v;
       r.zeros+=(v==0);r.word+=char('1'+v);
    }
    for(int i=1;i<m;i++)if(r.word.substr(i)+r.word.substr(0,i)<r.word)r.canonical=false;
    r.x[0]=center[t];
    for(int j=1;j<37;j++)r.x[j]=r.word[index37[j]]-'1';
    if(!feasible(r.x,0,goals[t][0],goals[t][1]))continue;
    for(size_t k=0;k<target.size();k++){
       auto g=target[k];
       int n=g[t]-h*sum-(t==3?3*g[6]:center[t]);
       int v=n/3;
       if(n%3 || abs(v)>r.zeros*h || (v-r.zeros*h)%2)continue;
       r.fit[tr(v)]|=U(1)<<k;
       r.allow|=U(1)<<k;
    }
    if(!r.allow)continue;
    for(int s=0;s<m;s++){
       int d=steps[s],a=0,plus[6]={},minus[6]={};
       for(int j=0;j<37;j++){
          a+=r.x[j]*r.x[(j+d)%37];
          if(j){
             plus[index37[j]]+=r.x[(j+d)%37];
             minus[index37[j]]+=r.x[(j+37-d)%37];
          }
       }
       if(s<d0)r.base|=unit(s,a);
       for(int i=0;i<m;i++){
          if(s<d0)r.own[i]|=unit(s,plus[i]+minus[i]);
          r.prev[i]|=unit(d0+s,minus[i]);
          r.next[i]|=unit(d0+s,plus[i]);
       }
    }
    rows[t].push_back(r);
 }
 need(rows[t].size()<=243);
}
static void cross(int t){
 for(auto& a:rows[t])for(auto& b:rows[t%3==2?t-2:t+1]){
    U v=0;
    for(int s=0;s<m;s++){
       int z=0;
       for(int j=0;j<37;j++)z+=a.x[j]*b.x[(j+steps[s])%37];
       v|=unit(d0+s,z);
    }
    interact[t].push_back(v);
 }
}
static U joins[10],keys[2][10],fitcount,linears,total[10],passed;
static const Row* ptr[6];
static U sol[9];
static int who[9],dim;
static void inspect(U v,U allow){
 int b[6]={};
 for(int i=0;i<zmax;i++)b[who[i]]+=digit(v,i+L);
 for(int i=0;i<6&&allow;i++)allow&=ptr[i]->fit[b[i]%3];
 if(!allow)return;
 ++passed;
 cout<<"lift";
 for(auto a:ptr)cout<<" "<<a->word;
 cout<<" ";
 for(int i=0;i<zmax;i++)cout<<digit(v,i+L);
 cout<<" "<<allow<<"\n";
}
static void kernel(int i,U v,U allow){
 if(i==dim){inspect(v,allow);return;}
 kernel(i+1,v,allow);
 kernel(i+1,add3(v,sol[i]),allow);
 kernel(i+1,add3(v,neg(sol[i])),allow);
}
static void linear(U allow){
 ++fitcount;
 U base[12]={};
 dim=0;
 int n=0;
 for(int t=0;t<6;t++){
    auto& x=*ptr[t];
    int k=t-t%3;
    for(int i=0;i<m;i++)if(x.word[i]=='1'){
       U col=add3(ptr[k+(t+1)%3]->next[i],ptr[k+(t+2)%3]->prev[i])|x.own[i];
       who[n]=t;
       U w=col|unit(L+n,1);n++;
       for(;;){
          int bit=int(unsigned(w|(w>>32))&((1u<<L)-1));
          if(!bit){sol[dim++]=w;break;}
          int r=__builtin_ctz(unsigned(bit));
          if(digit(w,r)==2)w=neg(w);
          if(!base[r]){base[r]=w;break;}
          w=add3(w,neg(base[r]));
       }
    }
 }
 need(n==zmax);
 ++total[dim];
 if(dim){++linears;kernel(0,0,allow);}
 else inspect(0,allow);
}
struct Link{int next;W word;U ok;};
static vector<int> head;
static vector<Link> nodes;
static void enumerate(int s){
 int t=3*s;
 auto& a=rows[t];auto& b=rows[t+1];auto& c=rows[t+2];
 for(W i=0;i<a.size();++i){
    if(!s&&!a[i].canonical)continue;
    for(W j=0;j<b.size();++j){
       int f=a[i].zeros+b[j].zeros;
       U allowed=a[i].allow&b[j].allow;
       if(!allowed||f>zmax)continue;
       U fixed=add3(a[i].base,b[j].base)|interact[t][i*b.size()+j];
       for(W k=0;k<c.size();++k){
          int r=f+c[k].zeros;
          U ok=allowed&c[k].allow;
          if(r>zmax||!ok)continue;
          U e=add3(add3(fixed,c[k].base),add3(interact[t+1][j*c.size()+k],interact[t+2][k*a.size()+i]));
          ++keys[s][r];
          if(!s){
             int z=r*pow3[L]+number(e);
             int p=int(nodes.size());
             nodes.push_back({head[z],i|(j<<8)|(k<<16),ok});
             head[z]=p;
          }else{
             int z=(zmax-r)*pow3[L]+number(neg(e));
             for(int p=head[z];p>=0;p=nodes[p].next){
                ++joins[r];
                auto& u=nodes[p];
                if(!(ok&u.ok))continue;
                for(int l=0;l<3;l++)ptr[l]=&rows[l][(u.word>>(8*l))&255];
                ptr[3]=&a[i];ptr[4]=&b[j];ptr[5]=&c[k];
                linear(ok&u.ok);
             }
          }
       }
    }
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 cin>>h;need(h==6||h==9);
 m=36/h;d0=h==6?6:2;L=m+d0;zmax=54/h;
 for(auto& a:goals)need(bool(cin>>a[0]>>a[1]));
 int n;cin>>n;need(0<n&&n<=64);
 for(int i=0;i<n;i++){
    Goal g;
    for(int& v:g)need(bool(cin>>v));
    target.push_back(g);
 }
 pow3[0]=1;for(int i=1;i<=12;i++)pow3[i]=3*pow3[i-1];
 for(int i=1;i<4096;i++)tern[i]=3*tern[i/2]+(i&1);
 for(int j=0,u=1;j<36;j++,u=2*u%37){index37[u]=j%m;if(j<m)steps[j]=u;}
 for(int t=0;t<6;t++)prepare(t);
 for(int t=0;t<6;t++)cross(t);
 cout<<"lists";
 for(auto& a:rows)cout<<" "<<a.size();
 cout<<endl;
 head.assign((1+zmax)*pow3[L],-1);
 for(int s=0;s<2;s++){
    enumerate(s);
    cout<<"rows "<<s;
    for(int i=0;i<=zmax;i++)cout<<" "<<keys[s][i];
    cout<<endl;
 }
 cout<<"joins";for(int i=0;i<=zmax;i++)cout<<" "<<joins[i];
 cout<<"\ncompatible "<<fitcount<<" "<<linears<<" "<<passed;
 cout<<"\nnullity";for(int i=0;i<=zmax;i++)cout<<" "<<total[i];
 cout<<endl;
}
