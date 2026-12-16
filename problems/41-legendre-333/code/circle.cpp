// Quadratic characters on a norm-one circle, candidate generator.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=__uint128_t;
using Four=array<int,4>;
static void check(bool x){if(!x){cerr<<"invalid field input\n";exit(2);}}
static constexpr V all=(V(1)<<110)-1;
static V bit(int j){return V(1)<<j;}
static uint32_t wt[110];
static int indices[110],c[333],id[333];
static int fcount,act[6][160],freq[60],num;
static uint8_t col[160][110];
static uint8_t eligible[1<<20];
static U stats[10];
struct Point{int x,y;};
static Point tab[60][14][256];static Point origin[60][3];
static void prepare(){
  int cut;check(bool(cin>>cut)&&cut==25846028);
  for(int& x:c)check(bool(cin>>x));
  fill(id,id+333,-1);
  for(int i=0;i<110;i++){
     int v;check(bool(cin>>v)&&v>0&&v<333&&v%111);
     indices[i]=v;
     for(int h=0,r=v;h<3;h++,r=r*121%333){
        check(id[r]==-1);id[r]=i;
     }
     uint32_t x=1;
     if(v%3)x+=1u<<(v%3==1?7:13);
     else if(v%9<6)x+=1u<<(v%9==0?19:23);
     wt[i]=x;
  }
  check(bool(cin>>fcount)&&fcount>4&&fcount<=160);
  for(int i=0;i<fcount;i++){
     string s;check(bool(cin>>s)&&s.size()==110&&s[0]=='0');
     for(int j=0;j<110;j++){
        check(s[j]=='0'||s[j]=='1');col[i][j]=s[j]-'0';
     }
  }
  for(auto& a:act)for(int k=0;k<fcount;k++)check(bool(cin>>a[k])&&0<=a[k]&&a[k]<fcount);
  int n;check(bool(cin>>n)&&n>0);
  for(int i=0;i<n;i++){
     int a,b,t,d,e,r;check(bool(cin>>a>>b>>t>>d>>e>>r));
     check(a+b+t+d+e==55&&r>=0&&r<3);
     for(int s=0;s<2;s++){
         int k=d+64*e+4096*a+65536*b;
         check(k>=0&&k<(1<<20));
         eligible[k]|=1u<<(3*s+r);
         a=12-a;b=12-b;d=37-d;e=37-e;
     }
  }
  bool used[333]{};
  for(int j=1;j<333;j++){
     int d=(j*29)%333;if(used[d])continue;
     freq[num++]=d;check(num<60);
     for(int h=0;h<3;h++,d=d*121%333)used[d]=used[333-d]=true;
  }
  check(num==56);
  for(int k=0;k<num;k++){
      for(int i=0;i<3;i++){
         int t=freq[k]*111*i%333;
         origin[k][i]={-2*c[t],-2*c[(t+111)%333]};
      }
      for(int b=0;b<14;b++){
         auto a=tab[k][b];
         for(unsigned j=1;j<256;j++){
             unsigned u=__builtin_ctz(j);
             int h=b*8+u;
             if(h>=110)continue;
             Point p=a[j&(j-1)];
             for(int w=0,v=indices[h];w<3;w++,v=v*121%333){
                 int t=v*freq[k]%333;p.x-=2*c[t];p.y-=2*c[(t+111)%333];
             }
             a[j]=p;
         }
      }
  }
}
static inline void screen(V x,unsigned m,const Four& a,int mask){
    ++stats[5];
    uint8_t data[14];
    V z=x;
    for(int j=0;j<14;j++,z>>=8)data[j]=uint8_t(z);
    for(int k=0;k<num;k++){
       int u=0,v=0;
       for(int b=0;b<14;b++){
           Point h=tab[k][b][data[b]];u+=h.x;v+=h.y;
       }
       unsigned kept=0;
       for(unsigned s=m;s;s&=s-1){
          int i=__builtin_ctz(s);
          int64_t q=u+origin[k][i].x,r=v+origin[k][i].y;
          if(4*(q*q+q*r+r*r)<=3LL*25846400*25846400)kept|=1u<<i;
       }
       m=kept;
       if(!m)return;
       if(k==8)stats[6]++;
       if(k==23)stats[7]++;
       if(k==39)stats[8]++;
    }
    for(int i=0;i<3;i++)if(m>>i&1){
       stats[9]++;
       cout<<"word ";
       for(int j=0;j<333;j++)cout<<((j%111?bool(x&bit(id[j])):j==111*i)?'-':'+');
       for(int c:a)cout<<" "<<c;
       cout<<" "<<mask<<" "<<i<<endl;
    }
}
struct Sub {V r;uint32_t u;};
static void run(const Four& a){
   stats[0]++;
   for(int k=1;k<6;k++){
       Four r;
       for(int i=0;i<4;i++)r[i]=act[k][a[i]];
       sort(r.begin(),r.end());if(r<a)return;
   }
   stats[1]++;
   Sub atoms[16]{};
   uint32_t avail=0;
   for(int j=0;j<110;j++){
      unsigned q=0;
      for(int i=0;i<4;i++)q|=col[a[i]][j]<<i;
      atoms[q].r|=bit(j);atoms[q].u+=wt[j];avail|=1u<<q;
   }
   check(atoms[0].r&1);
   int head[56];fill(head,head+56,-1);
   int nex[256];
   Sub w[256]{};Sub t[256]{};
   for(unsigned h=0;h<256;h++){
       if(h){
          int i=__builtin_ctz(h),p=h&(h-1);
          w[h].r=w[p].r|atoms[i].r;w[h].u=w[p].u+atoms[i].u;
          t[h].r=t[p].r|atoms[i+8].r;t[h].u=t[p].u+atoms[i+8].u;
       }
       if(h&1||h&~avail)continue;
       unsigned j=w[h].u&127;
       if(j<=55){nex[h]=head[j];head[j]=h;}
   }
   stats[2]+=U(1)<<(__builtin_popcount(avail)-1);
   for(unsigned h=0;h<256;h++){
       if((h<<8)&~avail)continue;
       uint32_t j=t[h].u&127;
       if(j>55)continue;
       for(int k=head[55-j];k!=-1;k=nex[k]){
          ++stats[3];
          unsigned m=eligible[(t[h].u+w[k].u)>>7];
          if(!m)continue;
          stats[4]+=__builtin_popcount(m);
          V b=t[h].r|w[k].r;
          if(m&7)screen(b,m&7,a,(h<<8)|k);
          if(m>>3)screen(all^b,m>>3,a,65535^((h<<8)|k));
       }
   }
}
int main(int argc,char**argv){
  ios::sync_with_stdio(false);cin.tie(nullptr);prepare();
  int lo=argc>1?atoi(argv[1]):0,hi=argc>2?atoi(argv[2]):fcount;
  for(int i=lo;i<hi;i++){
     fill(stats,stats+10,0);
     for(int j=i+1;j<fcount;j++)for(int k=j+1;k<fcount;k++)
      for(int l=k+1;l<fcount;l++)run({i,j,k,l});
     cout<<"done "<<i;for(U v:stats)cout<<" "<<v;cout<<endl;
  }
}
