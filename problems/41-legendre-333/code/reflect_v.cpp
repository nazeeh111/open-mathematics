#include "ortho.hpp"
// Simultaneously test several second differences with one first difference.
#include <unordered_set>
static constexpr int m=10007;
static constexpr int MAX=5;
static int rsum,number;
static int total[MAX]{},center[MAX]{},degenerate[MAX]{};
static unordered_set<U> acceptable;
static int inv[m],first[m];
static int cross[6][12][12];
static int coeff[6][6];
static U passed[MAX][6];
static int red(int a){int b=a%m;return b<0?b+m:b;}
static void start(){
  fill(first,first+m,-1);
  inv[1]=1;
  for(int i=2;i<m;i++)inv[i]=m-(m/i)*inv[m%i]%m;
  for(int i=1;i<m;i++)need(i*inv[i]%m==1);
  for(int i=0;i<6;i++){
     int h=gen[i];
     for(int j=0;j<12;j++){
       int t=gen[j];
       for(int l=0;l<3;l++,t=t*10%37){
          cross[i][j][l]=ix[(t+h)%37];
          cross[i][j][3+l]=ix[(t+37-h)%37];
       }
     }
     for(int j=0;j<6;j++)coeff[i][j]=2*cs[(i+j)%12];
  }
}
static void full(const Vec& p,const Vec& r,int which){
    ++passed[which][1];
    int e=0;
    for(int i=0;i<=12;i++){
       int z=p[i]*p[i]+r[i]*r[i]-p[i]*r[i];
       e+=(i==12?1:3)*z;
    }
    if(e>163)return;
    ++passed[which][2];
    need(mass(p)==total[which]&&p[12]==center[which]&&mass(r)==rsum);
    Six f;
    for(int j=0;j<6;j++){
       int s=gen[j],a=dot(p,r,s);
       need(a==dot(r,p,s));
       f[j]=dot(p,p,s)+dot(r,r,s)-a;
    }
    ++passed[which][3];
    // Each nonprincipal squared magnitude has to be at most 167.
    // By Cauchy-Schwarz the error due to cosine rounding is < 36*167.
    for(int i=0;i<6;i++){
       int64_t w=e*1000000;
       for(int j=0;j<6;j++)w+=coeff[i][j]*f[j];
       if(w>167006100)return;
    }
    ++passed[which][4];
    bool degenerateRow=(p==r||p==Vec{});
    if(degenerateRow){
        need(degenerate[which]);
        if(!acceptable.count(key(f)))return;
    }
    ++passed[which][5];
    for(int& a:f)a=-a;
    cout<<"v "<<which<<" "<<pack(r)<<" "<<pack(p)<<" "<<key(f)<<"\n";
}
struct Entry{int i,j,k,next,slot;};
struct System {
    int a[7][12+MAX]{},ord[12],low[12],high[12];
    void build(const Vec& r){
       int h=0;
       for(int k=0;k<=3;k++)for(int i=0;i<12;i++)if(abs(r[i])==k)ord[h++]=i;
       for(int i=0;i<12;i++){
          int j=ord[i];low[i]=max(-3,r[j]-3);high[i]=min(3,r[j]+3);
       }
       for(int i=0;i<6;i++){
          for(int j=0;j<12;j++){
             const int* c=cross[i][ord[j]];
             a[i][j]=red(r[c[0]]+r[c[1]]+r[c[2]]-r[c[3]]-r[c[4]]-r[c[5]]);
          }
          int x=r[(i+6)%12]-r[i];
          for(int j=0;j<number;j++)a[i][12+j]=red(x*center[j]);
       }
       for(int i=0;i<12;i++)a[6][i]=1;
       for(int i=0;i<number;i++)a[6][12+i]=red((total[i]-center[i])/3);
       for(int j=0;j<7;j++){
          int i=j,b=j;
          for(;b<12;b++){
             i=j;while(i<7&&!a[i][b])++i;
             if(i<7)break;
          }
          need(b<12);
          if(b!=j){
             for(int t=0;t<7;t++)swap(a[t][b],a[t][j]);
             swap(ord[b],ord[j]);swap(low[b],low[j]);swap(high[b],high[j]);
          }
          if(i!=j)swap(a[i],a[j]);
          int scale=inv[a[j][j]];
          for(int t=j;t<12+number;t++)a[j][t]=a[j][t]*scale%m;
          for(int k=0;k<7;k++)if(k!=j&&a[k][j]){
             int x=m-a[k][j];a[k][j]=0;
             for(int t=j+1;t<12+number;t++)a[k][t]=(a[k][t]+x*a[j][t])%m;
          }
       }
    }
    // Reduce the seventh pivot modulo m, equating the contributions
    // from its two free neighbors and the last three free columns.
    // Every collision is stored. Reconstruct the other six pivots.
    void run(const Vec& r){
       build(r);int* q=a[6];
       int size=0;
       Entry e[343];Vec p{};
       for(int i=low[6];i<=high[6];i++)
       for(int j=low[7];j<=high[7];j++)
       for(int k=low[8];k<=high[8];k++){
           int b=red(i+j*q[7]+k*q[8]);
           e[size]={i,j,k,first[b],b};first[b]=size++;
       }
       for(int l=low[9];l<=high[9];l++)
       for(int u=low[10];u<=high[10];u++)
       for(int v=low[11];v<=high[11];v++){
           int w=l*q[9]+u*q[10]+v*q[11];
           for(int h=0;h<number;h++){
              for(int it=first[red(q[12+h]-w)];it>=0;it=e[it].next){
                  ++passed[h][0];
                  auto t=e[it];
                  int i=0;
                  for(;i<6;i++){
                     int* z=a[i];
                     int y=red(z[12+h]-t.j*z[7]-t.k*z[8]-l*z[9]-u*z[10]-v*z[11]+3)-3;
                     if(y<low[i]||y>high[i])break;
                     p[ord[i]]=y;
                  }
                  if(i==6){
                     p[ord[6]]=t.i;p[ord[7]]=t.j;p[ord[8]]=t.k;
                     p[ord[9]]=l;p[ord[10]]=u;p[ord[11]]=v;p[12]=center[h];
                     full(p,r,h);
                  }
              }
           }
       }
       for(int t=0;t<size;t++)first[e[t].slot]=-1;
    }
};
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  prepare();start();int b,n;
  need(bool(cin>>rsum>>b>>number)&&number>0&&number<=MAX);
  for(int i=0;i<number;i++){
     need(bool(cin>>total[i]>>center[i]>>degenerate[i]));
     need((total[i]-center[i])%3==0);
  }
  need(bool(cin>>n)&&n>=0);
  for(int i=0;i<n;i++){U q;need(bool(cin>>q));acceptable.insert(q);}
  Source source;
  auto probe=[&](const Vec& r){
     System sys;sys.run(r);
  };
  source.run(b,rsum,222,14925000,probe);
  cout<<"done "<<rsum<<" "<<b<<" "<<source.tried<<" "<<source.accepted;
  for(int i=0;i<number;i++)for(U a:passed[i])cout<<" "<<a;
  cout<<endl;
}
