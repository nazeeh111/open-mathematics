// Class test at spacing six. Match the cyclic image of each ternary
// class and the series of the common rational quotient over F_5.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <tuple>
#include <string>
#include <ctime>
using namespace std;
using U=uint64_t;
using Row=array<int8_t,16>;
struct New {int a,b,c,d,add;};
vector<New> lists[2][2][5];
int mod5(int i){return (i+100)%5;}
void prep(){
 for(int e=0;e<2;e++)for(int center=0;center<2;center++)
 for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)
 for(int c=-1;c<=1;c++)for(int d=-1;d<=1;d++){
    if(center&&(c!=a||d!=b))continue;
    lists[e][center][mod5((e?-1:1)*(a-b)+c+d)].push_back({a,b,c,d,abs(a)+abs(b)+(center?0:abs(c)+abs(d))});
 }
}
U nodes=0,leaves=0,calls=0,hits=0;
int norm(Row z){int t=0;for(int x:z)t+=abs(x);return t;}
using List=vector<U>;
struct Solver{
 List valid;
 int flip;
 int a[32]{},b[32]{};
 int d,eps,total=20;
 bool test(){
   leaves++;
   for(int h=(d-1)/2;h>=1;h--){
      int off=0;for(int i=0;i+h<=d;i++)off+=a[i]*a[i+h]+b[i]*b[i+h];
      if(off%5)return false;
   }
   hits++;
   int R[28]={1};
   U v=0;
   for(int i=1;i<28;i++){
      int t=i<=d?b[i]:0;
      for(int j=1;j<=min(i,d);j++)t-=R[i-j]*a[j];
      R[i]=(t%5+5)%5;
      v=v*5+R[i];
   }
   valid.push_back(v*2+flip);
   return false;
 }
 static inline int slots(int L,int R,int r){
   return ((R+8-r)>>3)-((L+7-r)>>3);
 }
 bool visit(int j,int budget,Row z,int need){
    ++nodes;
    int k=d-j;
    if(j>k)return !budget&&!need&&test();
    int off=0;for(int i=1;i<j;i++)off+=a[i]*a[k+i]+b[i]*b[k+i];
    int r=j&7,s=k&7;
    int c=slots(j+1,k-1,r),f=slots(j+1,k-1,s);
    bool cross=j==k;
    if(c<0)c=0;if(f<0)f=0;
    int q=need-abs(z[r])-abs(z[r+8]);
    if(r!=s)q-=abs(z[s])+abs(z[s+8]);
    for(auto t:lists[eps][cross][mod5(-off)]){
       int cost=budget-t.add;
       if(cost<q||(cost>2*(k-j-1)&&!cross))continue;
       int x=z[r]-t.a,y=z[r+8]-t.b;
       if(r==s&&!cross)x-=t.c,y-=t.d;
       if(abs(x)>c||abs(y)>c)continue;
       int m=q+abs(x)+abs(y);if(m>cost)continue;
       Row v=z;
       if(r!=s){
           int i=z[s]-t.c,l=z[s+8]-t.d;
           if(abs(i)>f||abs(l)>f)continue;
           m+=abs(i)+abs(l);if(m>cost)continue;
           v[s]=i;v[s+8]=l;
       }
       v[r]=x;v[r+8]=y;
       a[j]=t.a;b[j]=t.b;a[k]=t.c;b[k]=t.d;
       if(visit(j+1,cost,v,m))return true;
    }
    return false;
 }
 bool candidate(Row w,int L,bool first){
    calls++;
    auto upper=[&](int x,int y,Row u){
      for(int j=0;j<16;j++)if(abs(u[j])>slots(x,y,j&7))return false;
      return true;
    };
    if(!upper(0,L-1,w))return false;
    for(d=9;d<L;d++)for(int i=0;i+d<L&&(!first||i==0);i++){
       if(!upper(i,i+d,w))continue;
       for(int sx:{1,-1})for(int sy:{1,-1})for(eps=0;eps<2;eps++){
           flip=sx!=sy;Row z{};
           for(int j=0;j<8;j++)z[j]=sx*w[(i+j)%8],z[8+j]=sy*w[8+(i+j)%8];
           a[0]=b[0]=1;a[d]=eps?-1:1;b[d]=-a[d];
           --z[0];--z[8];z[d&7]-=a[d];z[8+(d&7)]-=b[d];
           int need=norm(z);
           if(need>total-4||!upper(1,d-1,z))continue;
           if(visit(1,total-4,z,need))return true;
       }
    }
    return false;
 }
};
struct Group{int r;Row target;int L;};
bool operator<(const Group& a,const Group& b){
  return make_tuple(-norm(a.target),a.L,a.r!=0,a.target)<make_tuple(-norm(b.target),b.L,b.r!=0,b.target);
}
U followers=0;

struct Follow{
 int L,total,rv[28],X[28],bound[29][8];
 bool start;
 bool visit(int i,int weight,Row z,int need,int last){
    ++followers;
    if(!weight)return !need&&last>=0;
    if(i>=L)return false;
    int v=0;
    for(int j=0;j<i;j++)v+=X[j]*rv[i-j];
    int m=i&7,n=m+8,no=need-abs(z[m])-abs(z[n]);
    for(int x=-1;x<=1;x++){
       if(!i&&start&&!x)continue;
       int b=((x+v+2)%5+5)%5-2;
       if(abs(b)>1)continue;
       int rem=weight-abs(x)-abs(b);
       if(rem<no||rem>2*(L-1-i))continue;
       Row f=z;
       f[m]-=x;f[n]-=b;
       if(abs(f[m])>bound[i+1][m]||abs(f[n])>bound[i+1][m])continue;
       int req=no+abs(f[m])+abs(f[n]);if(req>rem)continue;
       X[i]=x;
       int at=x||b?(x&&x==-b?i:-1):last;
       if(!rem){
         if(req||at<0)continue;
         // use just a necessary condition on the supplied prefix
         return true;
       }
       if(visit(i+1,rem,f,req,at))return true;
    }
    return false;
 }
 bool run(const Group& g,U code){
    L=g.L;start=g.r==0;
    int f=(code&1)?-1:1;code>>=1;
    rv[0]=1;
    for(int j=27;j>=1;j--){rv[j]=code%5;code/=5;}
    for(int i=0;i<=L;i++)for(int j=0;j<8;j++)
        bound[i][j]=Solver::slots(i,L-1,j);
    Row z=g.target;
    int need=norm(z);
    total=20+(need%2)*5;
    for(int j=0;j<16;j++)if(abs(z[j])>bound[0][j%8])return false;
    if(f<0)for(int j=8;j<16;j++)z[j]=-z[j];
    return visit(0,total,z,need,-1);
 }
};
map<Group,List> found;
map<pair<Group,U>,bool> remembered;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 prep();int u=atoi(argv[1]);assert(0<=u&&u<=14);
 int t,d;U key;string txt;
 int hit=0,jobs=0,steps=0,live=0,distinct=0;
 while(cin>>t>>d>>key>>txt){
    assert(txt.size()==64);
    {
       int s=d+u*6;
       if(s>85)continue;
       bool possible=true;
       for(int j=0;j<min(6,s);j++)if(!(t>>j&1)&&!(t>>((169-j-d)%6)&1))possible=false;
       if(!possible)continue;
       vector<Group> all;
       int j=0;
       for(int r=0;r<6;r++)if(t>>r&1){
          Row W{};
          for(int i=0;i<8;i++)W[i]=txt[j*16+i]-'I',W[8+i]=txt[j*16+8+((i+u)%8)]-'I';
          ++j;
          int L=(168-s-r)/6+1;
          assert(0<L&&L<=28);
          all.push_back({r,W,L});
       }
       sort(all.begin(),all.end(),[](auto&x,auto&y){
          if(norm(x.target)%2!=norm(y.target)%2)return norm(x.target)%2==0;
          return x<y;});
       assert(all.size()==4&&norm(all.front().target)>=12&&norm(all.back().target)%2);
       jobs++;
       auto it=found.find(all[0]);
       if(it==found.end()){
           const Group &g=all[0];Solver z;z.candidate(g.target,g.L,g.r==0);
           auto& x=z.valid;
           sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());
           distinct+=x.size();
           it=found.emplace(g,x).first;
       }
       if(!it->second.empty())live++;
       for(U v:it->second){
          bool ok=true;
          for(int i:{1,3,2}){
             auto &g=all[i];
             auto k=make_pair(g,v);
             if(!remembered.count(k)){
                Follow z;remembered[k]=z.run(g,v);
             }
             steps++;
             if(!remembered[k]){ok=false;break;}
          }
          if(ok){
             hit++;cout<<t<<' '<<d<<' '<<key<<' '<<txt<<' '<<s<<' '<<v<<'\n';
          }
       }
       if(!(jobs%5000))cerr<<jobs<<" cache "<<calls<<" passes "<<live<<" agree "<<hit<<" nodes "<<nodes<<" leaves "<<leaves<<" found "<<hits<<" unique "<<distinct<<" calls "<<steps<<" follow "<<followers<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;

    }
 }
 assert(cin.eof());
 cerr<<"finished "<<jobs<<" cache "<<calls<<" passes "<<live<<" agree "<<hit<<" nodes "<<nodes<<" leaves "<<leaves<<" found "<<hits<<" unique "<<distinct<<" calls "<<steps<<" follow "<<followers<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
 return !cout.flush();
}
