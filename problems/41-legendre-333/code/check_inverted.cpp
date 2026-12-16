// Independent sign reconstruction under -1 and 10. Cosines are summed on the 333 actual
// sites, and each sign triple is enumerated as an ordinary three-bit mask.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,36>;
using T=array<int,12>;
using Row=array<int,9>;
static const int cut=25846029;
static int z[333],kind[333],bitid[333],ord[37],freq[36],low[12],sum0;
static int cls[18]; // sum of the three signs
static vector<Row> shape;
static W weights[18][8];
static int act[18][8][3];
static T short0[18][4];
static U count0[9];
static string key;
static int mask0[18];
static int signbit(int m,int j){return (m>>j&1)*2-1;}
static int center(int x){return x%6==1||x%6==-5?1:-1;}
static void ensure(bool a){if(!a)abort();}
static void init(){
    int n;ensure(bool(cin>>n)&&n==25846028);
    for(int& x:z)ensure(bool(cin>>x));
    cin>>n;
    for(int k=0;k<n;k++){
         Row a;
         for(int j=0;j<5;j++){cin>>a[j];if(j)a[9-j]=a[j];}
         shape.push_back(a);
    }
    for(int k=0,y=1;k<36;k++,y=2*y%37)ord[y]=k%12;
    // Group the primitive frequencies by their common restriction to 3|r.
    for(int i=0;i<12;i++){
       int j=(7*i+5)%12,t=0;
       // Select coset representatives 2^j, in a different order.
       for(int k=1;k<333;k++)if(k%9==1||k%9==4||k%9==7){
           if(k%37==(1<<j)%37)freq[3*i+t++]=k;
       }
       ensure(t==3);
       for(int k=1;k<333;k++)if(k%9==3&&k%37==(1<<j)%37)low[i]=k;
       ensure(low[i]>0);
    }
    int seen[18][3]{};
    for(int k=0;k<333;k++){
        if(k%37==0){kind[k]=-1;continue;}
        int x=k;
        if(x%3==2||(x%3==0&&ord[x%37]>=6))x=333-x;
        int j=ord[x%37]+(x%3?6:0);
        int r=(x%9)/3;
        ++seen[j][r];kind[k]=j;bitid[k]=r;
        for(int m=0;m<8;m++){
             int a=signbit(m,r);
             for(int f=0;f<36;f++)weights[j][m][f]+=a*z[k*freq[f]%333];
             if(j<6&&k%9==0)act[j][m][0]+=a;
             if(k%9==1)act[j][m][1]+=a;
             if(k%9==4)act[j][m][2]+=a;
        }
        if(!r)for(int v=0;v<4;v++)for(int f=0;f<12;f++)
            short0[j][v][f]+=(2*v-6)*z[k*low[f]%333];
    }
    for(auto& a:seen)for(int i:a)ensure(i==6);
}
struct Left{T value;int code;};
struct Table{
    Left left[729];U bucket[12][129][12];int size=0,len=0;
    void fill0(){
       len=(size+63)/64;
       for(int i=0;i<12;i++){
           for(auto& h:bucket[i])fill(h,h+len,0);
           for(int j=0;j<size;j++){
               int b=(left[j].value[i]+(1<<27))>>21;
               ensure(0<=b&&b<128);
               bucket[i][b+1][j/64]|=U(1)<<(j%64);
           }
           for(int k=1;k<=128;k++)for(int b=0;b<len;b++)bucket[i][k][b]|=bucket[i][k-1][b];
       }
    }
};
static Table tabs[7];
struct Goal{int id;W shift;int tab;};
static vector<Goal> lookup[13][13];
static vector<int> bits[4];
static void leftchoices(int j,int r,int code,const T& v){
    if(j<0){
       auto& u=tabs[(r+36)/12];
       u.left[u.size++]={v,code};return;
    }
    for(int b:bits[(cls[j]+3)/2]){
        T t;
        for(int i=0;i<12;i++){
            t[i]=v[i]+weights[j][b][3*i];
            ensure(weights[j][b][3*i]==weights[j][b][3*i+1]&&weights[j][b][3*i]==weights[j][b][3*i+2]);
        }
        leftchoices(j-1,r+act[j][b][0],8*code+b,t);
    }
}
static void emit(int id,int code){
    for(int j=0;j<6;j++){mask0[j]=code&7;code>>=3;}
    int row[333];
    for(int i=0;i<333;i++)row[i]=kind[i]==-1?center(shape[id][i%9]):signbit(mask0[kind[i]],bitid[i]);
    for(int u=1;u<=166;u++){
        int q=0;for(int i=0;i<333;i++)q+=row[i]*z[i*u%333];
        ensure(abs(q)<=25851000);
    }
    cout<<"row "<<id<<" ";
    for(int i:row)cout<<(i>0?'+':'-');
    cout<<"\n";
}
static void match(const W& v,const Goal& g){
    const Table& h=tabs[g.tab];
    int n=h.len;
    if(!n)return;
    count0[3]+=h.size;count0[4]++;
    U alive[12];fill(alive,alive+n,~U(0));
    for(int j=0;j<12;j++){
        int i=j*3;
        int a=v[i]+g.shift[i],b=v[i+1]+g.shift[i+1],c=v[i+2]+g.shift[i+2];
        int lo=(1<<27)-cut-min({a,b,c}),hi=(1<<27)+cut-max({a,b,c});
        if(hi<lo||hi<0||lo>=(1<<28))return;
        int l=max(lo,0)>>21,r=1+(min(hi,(1<<28)-1)>>21);
        U t=0;
        for(int k=0;k<n;k++){
            alive[k]&=h.bucket[j][r][k]&~h.bucket[j][l][k];
            t|=alive[k];
        }
        if(!t)return;
    }
    for(int k=0;k<n;k++)for(U t=alive[k];t;t&=t-1){
        ++count0[5];
        int i=64*k+__builtin_ctzll(t);ensure(i<h.size);
        const auto& l=h.left[i];bool good=true;
        for(int f=35;f>=0;f--)if(abs(l.value[f/3]+v[f]+g.shift[f])>cut){good=false;break;}
        if(good){++count0[6];emit(g.id,l.code);}
    }
}
static int plan[12];
static void rightchoices(int j,int r,int s,const W& v){
   if(!j){
        for(auto& q:lookup[(r+36)/6][(s+36)/6])match(v,q);
        return;
   }
   int i=plan[j-1];
   for(int b:bits[(cls[i]+3)/2]){
       W u;mask0[i]=b;
       for(int f=0;f<36;f++)u[f]=v[f]+weights[i][b][f];
       rightchoices(j-1,r+act[i][b][1],s+act[i][b][2],u);
   }
}
static void lifts(int s){
   ++count0[2];
   for(auto& h:tabs)h.size=h.len=0;
   leftchoices(5,0,0,T{});
   vector<pair<int,int>> loaded;bool use[7]{};
   for(int a=0;a<int(shape.size());a++){
       auto& x=shape[a];
       if(x[0]+2*x[3]!=s)continue;
       int i=(x[1]-center(x[1])+36)/6,k=(x[4]-center(x[4])+36)/6;
       int b=(x[0]-1+36)/12;
       W v{};
       for(int t=0;t<333;t+=37)for(int f=0;f<36;f++)v[f]+=center(x[t%9])*z[freq[f]*t%333];
       lookup[i][k].push_back({a,v,b});use[b]=true;
       loaded.emplace_back(i,k);
   }
   for(int j=0;j<7;j++)if(use[j])tabs[j].fill0();
   int n=0;
   for(int a=0;a<2;a++)for(int j=6;j<18;j++)if((abs(cls[j])==3)==(a==1))plan[n++]=j;
   rightchoices(n,0,0,W{});
   for(auto [i,j]:loaded)lookup[i][j].clear();
}
struct Fold{int u,v,w,e;T vals;};
static vector<Fold> choices0[6];
static void columns(int j,int r,int e,int cmp,const T& sums){
    if(e>9||abs(r)>3*(j+1))return;
    if(j<0){
        ++count0[0];
        for(int t:sums)if(abs(t)>25846028)return;
        ++count0[1];if(cmp<=0)lifts(sum0);
        return;
    }
    for(auto& a:choices0[j]){
        cls[j]=a.u;cls[6+j]=a.v;cls[12+j]=a.w;
        T nxt;for(int i=0;i<12;i++)nxt[i]=sums[i]+a.vals[i];
        columns(j-1,r-a.u,e+a.e,cmp?cmp:a.v-a.w,nxt);
    }
}
static void run(){
    fill(count0,count0+9,0);
    for(int j=0;j<6;j++){
        choices0[j].clear();
        for(int i=0;i<64;i++){
            int u=i%4,v=i/4%4,w=i/16;
            if(u+v+w!=key[j]-'0')continue;
            T a;
            for(int t=0;t<12;t++)a[t]=short0[j][u][t]+short0[6+j][v][t]+short0[12+j][w][t];
            choices0[j].push_back({2*u-3,2*v-3,2*w-3,(u%3==0)+(v%3==0)+(w%3==0),a});
        }
    }
    for(int s:{-13,3,11}){
        sum0=s;
        int a0=s==3?3:-1;
        T h{};
        for(int i=0;i<12;i++){
            for(int j=0;j<111;j+=37){
                int a=j?(1-a0)/2:a0;
                h[i]+=(a-3)*z[low[i]*j%333];
            }
        }
        columns(5,(s-a0)/6,0,0,h);
    }
    cout<<"done "<<key;for(int i=0;i<7;i++)cout<<" "<<count0[i];cout<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    for(int b=0;b<8;b++)bits[__builtin_popcount(b)].push_back(b);
    while(cin>>key)run();
}
