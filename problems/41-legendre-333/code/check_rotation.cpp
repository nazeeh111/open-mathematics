// Alternative calculation for two rotating rows on F_37.
// Binary cyclic arithmetic uses all 37 bits, eliminating the constant
// coefficient at the end. Count directed differences on actual supports.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Nine=array<int,9>;
using Triple=array<unsigned,3>;
using Packed=array<U,2>;
static void test(bool x){if(!x){cerr<<"rotation cross-check failed\n";exit(2);}}
static constexpr U full=(1ULL<<37)-1;
static U bit(int k){return 1ULL<<k;}
static int pop(U v){return __builtin_popcountll(v);}
static U plus_d(U x,int d){return ((x<<d)&full)|(x>>(37-d));}
static U dil(U a,int h){
    U u=0;for(int j=1;j<37;j++)if((a>>j)&1)u|=bit((j*h)%37);
    return u;
}
static U cross(U x,U y){
    U t=0;
    for(int j=0;j<37;j++)if((x>>j)&1)t^=plus_d(y,37-j);
    return t;
}
static U canon(U x){return x&1?x^full:x;}
static U qr,lo[4096],hi[24];
static int exp16[9],twoPower[36],ix[37];
static unsigned short table[4096][4096];
static int cut(U x){
    int w=0;
    for(int i=0;i<12;i++)if((x>>twoPower[i])&1)w|=1<<i;
    test(lo[w]==x);
    return w;
}
static void init(){
    for(int i=0,t=1;i<36;i++,t=t*2%37){
        twoPower[i]=t;ix[t]=i%12;
        if(i%2==0)qr|=bit(t);
    }
    for(int j=0,w=1;j<9;j++,w=w*16%37)exp16[j]=w;
    for(int i=0;i<4096;i++)for(int k=1;k<37;k++)if(i>>ix[k]&1)lo[i]|=bit(k);
    for(int j=0;j<24;j++)hi[j]=bit(twoPower[j])|bit(twoPower[j%12+24]);
    for(int i=1;i<4096;i++)for(int j=1;j<4096;j++){
        if((i&(i-1))==0&&(j&(j-1))==0)table[i][j]=cut(canon(cross(lo[i],lo[j])));
        else if(i&(i-1))table[i][j]=table[i&(i-1)][j]^table[i&-i][j];
        else table[i][j]=table[i][j&(j-1)]^table[i][j&-j];
    }
}
static struct Row{
    int base; // index 0 or 1 on the first row at this r
    bool negate[2],inner[2]; // indexed by the base
} label[9];
static int totalFlip[2],corrShift,first[3],mixcount,perm0[2][3];
static U cnt[10];
static int orient[2];
static vector<pair<int,int>> keys;
static map<int,int> dims;
static void choose_low(){
   unsigned w[2][4096][3];
   int mask[3]{};unsigned e[2][3]{};
   for(int j=0;j<9;j++){
       int a=label[j].base,t=j%3;
       mask[t]^=a;
       for(int r=0;r<2;r++)e[r][t]^=label[j].inner[r^a]?4095:0;
   }
   vector<int> even[4096];
   int goal[4096];
   for(int i=0;i<4096;i++){
       int v=pop(i)%2^1;
       int q=0;
       for(int t=0;t<3;t++){
           int a=cut(dil(lo[i],exp16[t*orient[v]]))^e[v^mask[t]][t];
           w[v][i][t]=a;q^=table[a][a];
       }
       if(v)even[q].push_back(i);
       else goal[i]=4095^q;
   }
   keys.clear();
   for(int i=0;i<4096;i++)if(pop(i)&1)for(int j:even[goal[i]]){
       ++cnt[0];
       int s=0;
       for(int t=0;t<3;t++){
           int u=(t+1)%3;
           auto r=w[0][i][t],v=w[1][j][t];
           auto x=w[0][i][u],y=w[1][j][u];
           s^=mask[t]==mask[u]?(table[r][x]^table[v][y]):(table[r][y]^table[v][x]);
       }
       if(s)continue;
       ++cnt[1];bool ok=true;
       for(int d=2;d<37;d++){
           int p=cut(dil(lo[i],d)),q=cut(dil(lo[j],d));
           if(p<i||(p==i&&q<j))ok=false;
       }
       if(ok)keys.emplace_back(i,j);
   }
   cnt[2]=keys.size();
}
static vector<Nine> perms[2];
static void generate(int h,int t,Nine& p){
    if(t==3){perms[h].push_back(p);return;}
    Triple v={0,1,2};
    do{
       for(int k=0;k<3;k++)p[t+3*k]=(t*orient[h])%3+3*v[k];
       if(first[t]<0||int(v[first[t]])==perm0[h][t])generate(h,t+1,p);
    }while(next_permutation(v.begin(),v.end()));
}
// Evaluate the actual two binary equations including the low parts.
static Packed eq(U x,U y){
    U a[2][3]{};
    for(int j=0;j<9;j++)for(int k=0;k<2;k++){
        int i=label[j].base^k;
        U support=dil(k?y:x,exp16[perms[k][0][j]]);
        if(label[j].inner[k])support|=1;
        if(label[j].negate[k])support^=full;
        a[i][j%3]^=support;
    }
    Packed h={1,0};
    for(auto& b:a)for(int t=0;t<3;t++){
        h[0]^=cross(b[t],b[t]);
        h[1]^=cross(b[t],b[(t+1)%3]);
    }
    return {canon(h[0]),canon(h[1])};
}
static vector<Packed> kernel(U x,U y){
    test(eq(x,y)==Packed{});
    U rows[72]{};
    for(int j=0;j<48;j++){
        auto z=eq(x^(j<24?hi[j]:0),y^(j>=24?hi[j-24]:0));
        for(int k=0;k<72;k++)if((z[k/36]>>(k%36+1))&1)rows[k]|=bit(j);
    }
    int rank=0;
    vector<Packed> gen;
    for(int j=47;j>=0;j--){
        int k=rank;
        while(k<72&&!(rows[k]&bit(j)))k++;
        if(k==72)continue;
        swap(rows[k],rows[rank]);
        for(int i=0;i<72;i++)if(i!=rank&&(rows[i]&bit(j)))rows[i]^=rows[rank];
        rank++;
    }
    U piv=0;
    for(int i=0;i<rank;i++)piv|=bit(63-__builtin_clzll(rows[i]));
    for(int i=0;i<48;i++)if(!(piv&bit(i))){
        U a=bit(i);
        for(int k=0;k<rank;k++)if(rows[k]&bit(i))a|=rows[k]&piv;
        Packed c{};
        for(int j=0;j<48;j++)if(a&bit(j))c[j/24]^=hi[j%24];
        test(eq(c[0]^x,c[1]^y)==Packed{});
        gen.push_back(c);
    }
    test(int(gen.size())==48-rank&&gen.size()<=24);
    return gen;
}
struct Option{
    U w[9];int mass[18];
};
static vector<Option> blocks[2];
// Combine actual binary supports. The array index is r.
static void assemble(U mask,int b){
    U rows[9];int count[2][9][18];
    for(int k=0;k<9;k++){
        rows[k]=dil(mask,exp16[k]);
        for(int h=0;h<2;h++){
            U t=rows[k]|h;
            for(int d=1;d<=18;d++)count[h][k][d-1]=pop(t&plus_d(t,d));
        }
    }
    for(size_t k=0;k<perms[b].size();k++){
        auto& row=blocks[b][k];
        fill(row.mass,row.mass+18,0);
        for(int j=0;j<9;j++){
            int s=perms[b][k][j],h=label[j].inner[b];
            U v=rows[s]|h;
            row.w[j]=v^(label[j].negate[b]?full:0);
            for(int i=0;i<18;i++)row.mass[i]+=count[h][s][i];
        }
    }
}
static void check37(const Option& a,const Option& b){
    ++cnt[8];
    int y[2][37]{};
    for(int j=0;j<9;j++){
        int h=label[j].base;
        for(int k=0;k<37;k++){
            y[h][k]+=(a.w[j]>>k)&1;
            y[1-h][k]+=(b.w[j]>>k)&1;
        }
    }
    for(int i=1;i<=18;i++){
        int c=0;
        for(auto& t:y)for(int j=0;j<37;j++)c+=t[j]*t[(i+j)%37];
        if(c!=165*9)return;
    }
    ++cnt[9];
    // A match would still have to pass the remaining lags.
    for(int j=0;j<2;j++){
       for(int i=0;i<333;i++)cout<<(((j==label[i%9].base?a:b).w[i%9]>>(i%37))&1?'-':'+');
       cout<<endl;
    }
}
static inline void join(U a,U b){
    if(pop(a)!=17||pop(b)!=14)return;
    ++cnt[5];
    int m=totalFlip[0]*pop(a&qr)+totalFlip[1]*pop(b&qr);
    if(m%9)return;
    ++cnt[6];
    int value=0;
    for(int k=0;k<18;k+=2){
        int d=twoPower[k*2];
        value+=pop(a&plus_d(a,d))+pop(b&plus_d(b,d));
    }
    if(value+m/9+corrShift!=165)return;
    ++cnt[7];
    assemble(a,0);assemble(b,1);
    for(auto& u:blocks[0])for(auto& v:blocks[1]){
       int k=0;
       while(k<18&&u.mass[k]+v.mass[k]+corrShift==165)k++;
       if(k==18)check37(u,v);
    }
}
static void check(int i,int j){
   auto g=kernel(lo[i],lo[j]);
   dims[int(g.size())]++;
   vector<Packed> x={{lo[i],lo[j]}},y={{0,0}};
   for(auto t:g){
      auto& z=x.size()<=y.size()?x:y;
      int n=z.size();z.resize(n*2);
      for(int k=0;k<n;k++)z[n+k]={z[k][0]^t[0],z[k][1]^t[1]};
   }
   cnt[4]+=U(x.size())*y.size();
   for(auto& a:x)for(auto& b:y)join(a[0]^b[0],a[1]^b[1]);
}
static void run(int id,int m,int u,int v){
   orient[0]=u;orient[1]=v;
   fill(cnt,cnt+10,0);dims.clear();
   choose_low();
   if(keys.size()){
       int size=1;
       for(int j=1;j<mixcount;j++)size*=9;
       cnt[3]=size;
       for(int code=0;code<size;code++){
           int t0=code;
           for(int r=0;r<2;r++){
              int i=0;
              for(int t=0;t<3;t++)if(first[t]>=0){
                 if(i++)perm0[r][t]=t0%3,t0/=3;else perm0[r][t]=0;
              }
              Nine p;perms[r].clear();generate(r,0,p);
              test(perms[r].size()==size_t(mixcount==1?72:mixcount==2?24:8));
              blocks[r].resize(perms[r].size());
           }
           for(auto [a,b]:keys)check(a,b);
       }
   }
   cout<<id<<" "<<m<<" "<<u<<" "<<v;
   for(auto x:cnt)cout<<" "<<x;
   for(auto& t:dims)cout<<" "<<t.first<<":"<<t.second;
   cout<<endl;
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    test(argc==3);
    int l=atoi(argv[1]),h=atoi(argv[2]);
    string text;int id=0;
    while(cin>>text&&text=="found"){
       int f,g,m;cin>>f>>g>>m;
       ++id;test(f==2&&g==8);
       totalFlip[0]=totalFlip[1]=corrShift=0;
       for(int k=0;k<2;k++){
           if(k){cin>>text;test(text=="|");}
           for(int j=0;j<9;j++){
               int z;cin>>z;int b=k^(m>>j&1),v=abs(z)-(b?g:f);
               test(abs(v)==1);
               label[j].base=m>>j&1;
               label[j].inner[b]=v<0;label[j].negate[b]=z<0;
               totalFlip[b]+=v<0;
               if(z<0)corrShift+=37-2*((b?14:17)+(v<0));
           }
       }
       mixcount=0;
       for(int t=0;t<3;t++){
          first[t]=-1;
          for(int i=0;i<3;i++){
              int j=t+3*i;
              if(label[j].base!=label[(j+3)%9].base&&label[j].base!=label[(j+6)%9].base)
                 first[t]=i;
          }
          mixcount+=first[t]>=0;
       }
       test(mixcount>0);
       if(l<=id&&id<=h)for(int u:{1,2})for(int v:{1,2})run(id,m,u,v);
    }
    test(id==47);
}
