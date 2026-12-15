// One projected row invariant under j -> 10 j. Look for autocorrelation
// invariant under j -> 16 j. Grouping the half lists imposes the three
// totals and the number of threes, without fixing individual phases.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using L=int64_t;
using F=uint32_t;
using U=uint64_t;
using T=array<int,3>;
using Row=array<int,111>;
constexpr U p=255297337;
constexpr F h=138294183;
static void need(bool b){if(!b){cerr<<"power test failed\n";abort();}}
struct Spec{ F q[4]; };
static Spec add(Spec a,const Spec& b){
 for(int i=0;i<4;i++)a.q[i]+=b.q[i];
 return a;
}
static F pw[111];
static int orbit[37],weights[13][3][4],order0[12],M[13];
static int mag(T a){return (abs(a[0])==3)+(abs(a[1])==3)+(abs(a[2])==3);}
static Spec image(int j,T a){
 Spec r{};
 for(int i=0;i<4;i++){
    L x=0;
    for(int t=0;t<3;t++)x+=L(weights[j][t][i])*a[t];
    r.q[i]=F((x%L(p)+L(p))%p);
 }
 return r;
}
struct Letter{T a;Spec b;};
static vector<Letter> letters[12];
struct Word{Spec v;F code;};
struct Bin{int x,y,n;vector<Word> list;};
static Bin halves[2][19*19*19];
static vector<int> slots;
static int index_of(int x,int y,int n){
 return ((x+18)/2*19+(y+18)/2)*19+n;
}
static void generate(int w,int j,int x,int y,int n,Spec a,F c){
 if(n>18)return;
 if(j==6){
    int k=index_of(x,y,n);
    Bin& z=halves[w][k];
    if(z.list.empty()){
       if(!w)slots.push_back(k);
       z.x=x;z.y=y;z.n=n;
    }
    z.list.push_back({a,c});
    return;
 }
 int o=order0[w*6+j];
 for(F i=0;i<letters[o].size();i++){
    auto& d=letters[o][i];
    generate(w,j+1,x+d.a[0],y+d.a[1],n+mag(d.a),add(a,d.b),c|(i<<(4*j)));
 }
}
static T center,totals;
static int budget;
static U probes,hits,already;
static void verify(F a,F b){
 ++probes;
 T q[13];q[12]=center;
 for(int i=0;i<12;i++){
    int j=order0[i];
    q[j]=letters[j].at(((i<6?a:b)>>(4*(i%6)))&15).a;
 }
 Row x{},c{};
 int u=0;
 T t{};
 for(int i=0;i<111;i++){
    x[i]=q[orbit[i%37]][i%3];
    t[i%3]+=x[i];
    if(i%37&&abs(x[i])==3)u++;
 }
 need(t==totals&&u==3*budget);
 for(int s=0;s<111;s++)for(int j=0;j<111;j++)c[s]+=x[j]*x[(j+s)%111];
 L v=0;
 for(int j=0;j<111;j++)v+=L(c[j])*(int(pw[j])-int(pw[16*j%111]));
 need(v%L(p)==0);
 for(int j=0;j<111;j++)if(c[j]!=c[16*j%111])return;
 bool fixed=true;
 for(int j=0;j<111;j++)if(x[j]!=x[16*j%111])fixed=false;
 if(fixed){++already;return;}
 ++hits;
 cout<<"row ";
 for(int y:x)cout<<(y+3)/2;
 cout<<"\n";
}
static bool same(const Spec& a,const Spec& b){
 // Each entry is a sum of <= 13 numbers less than p and fits in F.
 // The products fit in U.
 U x=U(a.q[0]+b.q[0])*(a.q[1]+b.q[1]);
 U y=U(a.q[2]+b.q[2])*(a.q[3]+b.q[3]);
 return x%p==y%p;
}
static void run(int i){
 for(auto& v:center)need(bool(cin>>v));
 need(bool(cin>>budget)&&budget>=0&&budget<=18);
 for(auto& v:totals)need(bool(cin>>v));
 int x=totals[0]-center[0],y=totals[1]-center[1];
 need(x%6==0&&y%6==0);
 need(center[0]+center[1]+center[2]==M[12]&&totals[0]+totals[1]+totals[2]==1);
 Spec d=image(12,center);
 U count=0;hits=probes=already=0;
 for(int s:slots){
    auto& left=halves[0][s];
    int u=x/3-left.x,v=y/3-left.y,n=budget-left.n;
    if(abs(u)>18||abs(v)>18||n<0)continue;
    auto& right=halves[1][index_of(u,v,n)];
    if(right.list.empty())continue;
    need(right.x==u&&right.y==v&&right.n==n);
    count+=U(left.list.size())*right.list.size();
    for(const auto& l:left.list){
       Spec a=add(d,l.v);
       for(const auto& r:right.list)
          if(same(a,r.v))verify(l.code,r.code);
    }
 }
 cout<<"test "<<i<<" "<<count<<" "<<probes<<" "<<already<<" "<<hits<<endl;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 U v=1;
 for(auto& a:pw){a=F(v);v=v*h%p;}
 need(v==1&&pw[3]!=1&&pw[37]!=1);
 orbit[0]=12;
 for(int i=0,d=1;i<36;i++,d=d*2%37)orbit[d]=i%12;
 int rot[]={1,110,16,95};
 for(int i=0;i<111;i++)for(int j=0;j<4;j++)
    weights[orbit[i%37]][i%3][j]+=pw[i*rot[j]%111];
 need(bool(cin>>M[12]));int s=M[12];
 for(int k=0;k<12;k++){
    need(bool(cin>>M[k]));s+=3*M[k];order0[k]=k;
    for(int a:{-3,-1,1,3})for(int b:{-3,-1,1,3})for(int c:{-3,-1,1,3})
       if(a+b+c==M[k])letters[k].push_back({{a,b,c},image(k,{a,b,c})});
    need(letters[k].size()>=1&&letters[k].size()<=12);
 }
 need(s==1);
 sort(order0,order0+12,[](int i,int j){return make_pair(letters[i].size(),i)>make_pair(letters[j].size(),j);});
 int a[12];for(int i=0;i<12;i++)a[i]=order0[i];
 for(int i=0;i<6;i++){order0[i]=a[2*i];order0[i+6]=a[2*i+1];}
 for(int r=0;r<2;r++)generate(r,0,0,0,0,Spec{},0);
 int n;need(bool(cin>>n)&&n>0);
 for(int i=0;i<n;i++)run(i);
}
