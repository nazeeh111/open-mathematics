// Five independent lists of lifts. Additive hash of twelve exact
// correlations with lag divisible by three. Every genuine lift must match.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Row=array<int,111>;
using T=array<int,3>;
static void need(bool b){if(!b){cerr<<"bad skew lift input or resource bound\n";exit(2);}}
static int cls[37],rep[12];
static U weight[12];
static U mix(U x){
 x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
 x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
 return x^(x>>31);
}
static int index111(int t,int j){return (37*t+75*j)%111;}
static U total;
static void init(){
 for(int i=0,j=1;i<36;i++,j=2*j%37){
    cls[j]=i%12;if(i<12)rep[i]=j;
 }
 for(int i=0;i<12;i++){
    weight[i]=mix((i+1)*UINT64_C(0x9e3779b97f4a7c15));
    total-=2*weight[i];
 }
}
struct Block{
 int pos,n,side;
 array<int,13> letter;
 T field[13],goal;
 vector<U> keys;
 void put(){
    T sums=field[12];
    if(!side)for(int j=0;j<6;j++)for(int k=0;k<3;k++)field[j+6][k]=-field[j][(3-k)%3];
    for(int j=0;j<12;j++)for(int k=0;k<3;k++)sums[k]+=3*field[j][k];
    if(sums!=goal)return;
    int a[3][37];
    for(int k=0;k<3;k++){
        a[k][0]=field[12][k];
        for(int j=1;j<37;j++)a[k][j]=field[cls[j]][k];
    }
    U key=0;
    for(int h=0;h<12;h++){
        int v=0;
        for(int k=0;k<3;k++)for(int j=0;j<37;j++)
           v+=a[k][j]*a[(k+h/6)%3][(j+rep[h%6])%37];
        key+=weight[h]*U(v);
    }
    keys.push_back(key*(1+(side==1)));
 }
 void gen(int i){
    if(i==n){put();return;}
    int a=letter[i];
    if(abs(a)==3){field[i].fill(a/3);gen(i+1);}
    else for(int k=0;k<3;k++){
       field[i].fill(a);field[i][k]=-a;
       gen(i+1);
    }
 }
 void run(int id,const Row& A,const int* X,int t){
    side=id;n=id==0?6:12;
    int s=0;
    for(int i=0;i<3;i++){
       int x=X[t+3*i];goal[i]=x;
       need((x+60)%6==1||(x+60)%6==5);
       s+=field[12][i]=((x+60)%6==1?1:-1);
    }
    if(s!=A[index111(t,0)])return;
    if(id==0&&field[12][0]!=1)return;
    for(int j=0;j<12;j++){
       letter[j]=A[index111(t,rep[j])];
       for(int k:{10,26})need(A[index111(t,k*rep[j]%37)]==letter[j]);
    }
    if(id==0)for(int j=0;j<6;j++)need(letter[j]+letter[j+6]==0);
    gen(0);
 }
};
struct HashSet{
 vector<U> h;
 bool zero=false;
 size_t mask;
 void init(U n){
    U w=4;while(w*7<n*10)w*=2;
    need(w<=67108864);mask=size_t(w-1);h.resize(w);
 }
 void add(U x){
    if(!x){zero=true;return;}
    size_t i=mix(x)&mask;
    while(h[i]&&h[i]!=x)i=(i+1)&mask;
    h[i]=x;
 }
 bool has(U x)const{
    if(!x)return zero;
    size_t i=mix(x)&mask;
    while(h[i]){if(h[i]==x)return true;i=(i+1)&mask;}
    return false;
 }
};
struct Join{
 Block part[5];
 HashSet dict;
 U hits=0,positive=0,target;
 template<bool fill> void rec(int mask,U v){
    if(!mask){
       if(fill)dict.add(v);
       else{
          hits+=dict.has(target-v);
          positive+=dict.has(total-v);
       }
       return;
    }
    int b=__builtin_ctz(unsigned(mask));
    for(U x:part[b].keys)rec<fill>(mask^(1<<b),v+x);
 }
 void run(int id){
    Row A,B;
    for(auto w:{&A,&B}){
       string s;need(bool(cin>>s)&&s.size()==111);
       for(int j=0;j<111;j++){
         need(s[j]>='0'&&s[j]<='3');
         (*w)[j]=2*(s[j]-'0')-3;
       }
    }
    need(A[0]==1);for(int j=1;j<111;j++)need(A[j]+A[111-j]==0);
    int X[9],Y[9];
    for(auto w:{X,Y})for(int j=0;j<9;j++)need(bool(cin>>w[j]));
    need(X[0]==1);for(int j=1;j<9;j++)need(X[j]+X[9-j]==0);
    for(int j=0;j<2;j++)part[j].run(j,A,X,j);
    for(int j=0;j<3;j++)part[j+2].run(j+2,B,Y,j);
    U w=1;
    cout<<"lift "<<id;
    for(auto& b:part){
        U k=b.keys.size();cout<<" "<<k;
        need(!k||w<=UINT64_MAX/k);
        w*=k;
    }
    if(!w){cout<<" 0 0 0 0 0"<<endl;return;}
    int m=0;
    U lo=0;
    for(int mask=1;mask<31;mask++){
        U s=1;for(int j=0;j<5;j++)if(mask>>j&1)s*=part[j].keys.size();
        if(s<=w/s&&s>lo){lo=s;m=mask;}
    }
    need(lo>0);
    dict.init(lo);target=total;total=0;
    for(auto& b:part)total+=b.keys[0];
    rec<true>(m,0);rec<false>(31^m,0);
    total=target;
    need(positive>0);
    cout<<" "<<m<<" "<<lo<<" "<<w/lo<<" "<<positive<<" "<<hits<<endl;
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);init();
 int id;
 while(cin>>id){Join job;job.run(id);}
}
