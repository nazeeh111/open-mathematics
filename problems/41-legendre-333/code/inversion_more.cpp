// Length 111 with common H3 on j and affine inversion on the first word.
// Input one pair of digit strings as in six-three.pairs, center 1 on the first and center 1 or -5 on the second.
// Only a necessary evaluation is used to index the first list. No collisions
// are discarded. Every reported match is tested as two integer sequences.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using F=uint32_t;
using T=array<int,3>;
using Row=array<int,111>;
constexpr F p=255297337,h=138294183;
static F powers[111];
static void need(bool c){if(!c){cerr<<"inconsistent projection search\n";abort();}}
struct Eval{
 F x=0,y=0;
 Eval operator+(Eval b)const{return {x+b.x,y+b.y};}
 F val()const{return F(U(x)*y%p);}
};
static int orbit[37];
static int weight[13][3][2];
static Eval image(int i,T a){
 I t[2]={};
 for(int r=0;r<3;r++)for(int k=0;k<2;k++)t[k]+=I(weight[i][r][k])*a[r];
 return {F((t[0]%p+p)%p),F((t[1]%p+p)%p)};
}
static int mag(T v){return (abs(v[0])==3)+(abs(v[1])==3)+(abs(v[2])==3);}
static void init(){
 U q=1;
 for(int j=0;j<111;j++){powers[j]=F(q);q=q*h%p;}
 need(q==1 && powers[3]!=1 && powers[37]!=1);
 orbit[0]=12;
 for(int i=0,x=1;i<36;i++,x=x*2%37)orbit[x]=i%12;
 for(int j=0;j<111;j++){
    int* w=weight[orbit[j%37]][j%3];
    w[0]+=powers[j];w[1]+=powers[(111-j)%111];
 }
}
static vector<T> letters[12],sym[6];
static vector<T> choices(char digit){
 vector<T> v;
 for(int a:{-3,-1,1,3})for(int b:{-3,-1,1,3})for(int c:{-3,-1,1,3})
    if((a+b+c+9)/2==digit-'0')v.push_back({a,b,c});
 need(!v.empty()&&v.size()<=12);
 return v;
}
static T ca{-1,1,1},cb;
static int b0,b1;
static T flip(T v){return {v[0],v[2],v[1]};}
static Row expand(U x,bool a){
 T f[13];f[12]=a?ca:cb;
 for(int i=0;i<(a?6:12);i++){
    f[i]=(a?sym[i]:letters[i]).at(x&15);x>>=4;
    if(a)f[i+6]=flip(f[i]);
 }
 Row v;
 for(int i=0;i<111;++i)v[i]=f[orbit[i%37]][i%3];
 return v;
}
static F exact(const Row& a){
 I x=0,y=0;
 for(int j=0;j<111;j++){x+=I(a[j])*powers[j];y+=I(a[j])*powers[(111-j)%111];}
 return F(((x%p+p)%p)*((y%p+p)%p)%p);
}
static U examined=0,hits=0;
static void check(F first,U second){
 ++examined;
 auto a=expand(first,true),b=expand(second,false);
 need((exact(a)+exact(b))%p==668);
 for(int s=0;s<111;s++){
    int score=0;
    for(int j=0;j<111;j++)score+=a[j]*a[(j+s)%111]+b[j]*b[(j+s)%111];
    if(score!=(s?-6:662))return;
 }
 ++hits;
 cout<<"match";
 for(auto& w:{a,b}){
    cout<<" ";for(int x:w)cout<<(x+3)/2;
 }
 cout<<"\n";
}
struct Entry{F key,id;};
static vector<Entry> table[10];
static U acount[10];
static Eval refl[6][12];
static void build(int i,int target,int n,F id,Eval e){
 if(i==6){
    if(!target&&n<=9){
       F val=(p+668-e.val())%p;
       table[n].push_back({val,id});acount[n]++;
       if(!(acount[n]&(acount[n]-1)))need(exact(expand(id,true))==e.val());
    }
    return;
 }
 for(F j=0;j<sym[i].size();j++){
    auto a=sym[i][j];
    build(i+1,target-a[0],n+mag(a),id|(j<<(4*i)),e+refl[i][j]);
 }
}
// Group half words by the first two totals and the number of threes.
struct Part{Eval e;F id;};
struct List{vector<Part> v;int a,b,n;};
static int index_of(int a,int b,int n){
 return (((a+18)/2)*19+(b+18)/2)*19+n;
}
static array<List,19*19*19> lists[2];
static vector<int> active[2];
static int perm[12];
static Eval wt[12][12];
static void half(int s,int i,int a,int b,int n,F id,Eval e){
 if(n>18)return;
 if(i==6){
    int k=index_of(a,b,n);
    auto& q=lists[s].at(k);
    if(q.v.empty()){q.a=a;q.b=b;q.n=n;active[s].push_back(k);}
    q.v.push_back({e,id});return;
 }
 int l=perm[6*s+i];
 for(F j=0;j<letters[l].size();j++){
    auto x=letters[l][j];
    half(s,i+1,a+x[0],b+x[1],n+mag(x),id|(j<<(4*i)),e+wt[l][j]);
 }
}
static void test(F x,F y,F i,const vector<Entry>& bucket){
 for(auto z:bucket)if(i==z.key){
 U r=0;
 F f=x,g=y;
 for(int k=0;k<6;k++){
    r|=U(f&15)<<(4*perm[k]);f>>=4;
    r|=U(g&15)<<(4*perm[k+6]);g>>=4;
 }
 check(z.id,r);
 }
}
static void search(int n){
 auto& rows=table[n];
 size_t t=16384;
 while(t<rows.size()*4)t*=2;
 vector<vector<Entry>> buckets(t);
 vector<U> have(t/64);
 for(auto r:rows){
    int k=r.key&(t-1);
    buckets[k].push_back(r);
    have[k>>6]|=U(1)<<(k&63);
 }
 U count=0;
 for(int j:active[0]){
    auto& a=lists[0][j];
    int u=b0-a.a,v=b1-a.b,m=18-2*n-a.n;
    if(abs(u)>18||abs(v)>18||m<0)continue;
    auto& b=lists[1][index_of(u,v,m)];
    if(b.v.empty())continue;
    need(m==b.n&&u==b.a&&v==b.b);
    count+=U(a.v.size())*b.v.size();
    for(auto& x:a.v){
       for(auto& y:b.v){
          F key=(x.e+y.e).val();
          F z=key&(t-1);
          if((have[z>>6]>>(z&63))&1)test(x.id,y.id,key,buckets[z]);
       }
    }
 }
 cout<<"split "<<n<<" "<<rows.size()<<" "<<count<<" "<<examined<<" "<<hits<<endl;
}
int main(){
 init();int mode;string x,y;cin>>mode>>x>>y;need(mode==256||mode==268);
 need(x.size()==6&&y.size()==13&&(y[0]=='5'||y[0]=='2'));
 int f=y[0]=='5'?3:-3;
 cb=mode==256?T{-1,-1,f}:T{-1,f,-1};
 b0=mode==256?-4:-2;b1=mode==256?2:(-3-f)/3;
 for(int i=0;i<6;i++){
    sym[i]=choices(x[i]);
    for(size_t j=0;j<sym[i].size();++j)refl[i][j]=image(i,sym[i][j])+image(i+6,flip(sym[i][j]));
 }
 for(int i=0;i<12;i++){
    letters[i]=choices(y[1+i]);perm[i]=i;
    for(size_t j=0;j<letters[i].size();++j)wt[i][j]=image(i,letters[i][j]);
 }
 sort(perm,perm+12,[](int i,int j){return make_pair(letters[i].size(),i)>make_pair(letters[j].size(),j);});
 int a[12];for(int j=0;j<12;j++)a[j]=perm[j];
 for(int j=0;j<6;j++){perm[j]=a[2*j];perm[j+6]=a[2*j+1];}
 build(0,mode==256?2:-2,0,0,image(12,ca));
 half(0,0,0,0,0,0,image(12,cb));half(1,0,0,0,0,0,Eval{});
 for(int j=0;j<=9;j++)if(!table[j].empty())search(j);
}
