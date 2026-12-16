// Two of three edges agree on one margin, switched twice on the other.
// The latter has the form L+18 delta_j for j=-1,1,w with L even.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <vector>
using namespace std;
using Mask=uint32_t;using U=uint64_t;
using Row=array<int,19>;
using Key=array<uint16_t,9>;
static int ell;
static Row v{};
static vector<int> slots;
static void demand(bool x){if(!x)abort();}
struct Field{
    int p=0,s[37]{};
    Mask table[18][443]{};
    int reduce(int64_t t)const{t%=p;return int(t<0?t+p:t);}
    void make(int prime,int trace){
        p=prime;
        bool sq[443]{};
        for(int i=0;i<p;i++){
           sq[i*i%p]=true;
           if(i>0)demand(reduce(i)!=0);
        }
        for(int j=2;j*j<=p;j++)demand(p%j);
        int a=2,b=trace;
        for(int j=0;j<37;j++){
            demand(!j||a!=2);s[j]=a;
            int z=reduce(trace*b-a);a=b;b=z;
        }
        demand(a==2&&b==trace);
        for(int j=1;j<=18;j++)for(int k=1;k<=18;k++){
           int x=s[j],y=s[ell*j%37],h=s[k*j%37];
           int d=reduce(h*h-4);
           demand(d);
           int r=1;while(4*d*r%p!=1)r++;
           int c=reduce((x-y)*(x-y)*r-1);
           for(int z=0;z<p;z++){
               int t=reduce(344+81*d-9*z*(x+y)+z*z*c);
               if(sq[t])table[j-1][z]|=1u<<(k-1);
           }
        }
    }
    Mask slow(Mask t)const{
        for(int j=1;t&&j<=18;j++){
            int b=v[0];
            for(int i=1;i<=18;i++)b+=v[i]*s[i*j%37];
            t&=table[j-1][reduce(b)];
        }
        return t;
    }
};
static Field A,B,C,D;
static constexpr int base=145;
static Mask filter[9][base*base];
static void init(){
    A.make(73,7);B.make(149,7);C.make(223,6);D.make(443,20);
    for(int i=0;i<9;i++)for(int j=0;j<base*base;j++)
        filter[i][j]=A.table[2*i][j%base%73]&A.table[2*i+1][j/base%73];
    for(int j=2;j<=18;j++)if(j!=ell)slots.push_back(j);
    demand(slots.size()==(ell?16:17));
    v[1]=-9;if(ell)v[ell]=-9;
}
struct Part{Key k;uint32_t code;};
static vector<Part> group[145][13];
static Key tracekey(int l,int r,bool large){
    Key k{};
    for(int j=1;j<=18;j++){
        int a=large?v[0]-9*A.s[j]-(ell?9*A.s[j*ell%37]:0):0;
        for(int i=l;i<r;i++)a+=v[slots[i]]*A.s[j*slots[i]%37];
        k[(j-1)/2]+=A.reduce(a)*(j%2?1:base);
    }
    return k;
}
static void small(int j,int s,int e,uint32_t code){
    if(j==8){group[72+s][e/8].push_back({tracekey(0,j,false),code});return;}
    for(int h=0;h<10;h++){
        int b=2*h-9;
        if(e+b*b+7-j>(ell?56:96))continue;
        v[slots[j]]=b;small(j+1,s+b,e+b*b,10*code+h);
    }
}
static U ways,nontriv,tuples,passes[4],seq;
static void other(Mask t,uint32_t code){
    for(int j=7;j>=0;j--){v[slots[j]]=2*int(code%10)-9;code/=10;}
    demand(t==A.slow((1u<<18)-1));
    ++nontriv;passes[0]+=__builtin_popcount(t);
    for(auto f:{&B,&C,&D}){
       t=f->slow(t);
       if(!t)return;
       int index=f==&B?1:f==&C?2:3;
       passes[index]+=__builtin_popcount(t);
    }
    cout<<"survivor "<<t;for(int a:v)cout<<" "<<a;cout<<endl;
}
static void join(const vector<Part>& words,const Key& k){
    ways+=words.size();
    for(auto& t:words){
       auto& w=t.k;
       Mask z=filter[0][k[0]+w[0]]&filter[1][k[1]+w[1]]&
              filter[2][k[2]+w[2]]&filter[3][k[3]+w[3]];
       if(!z)continue;
       z&=filter[4][k[4]+w[4]]&filter[5][k[5]+w[5]]&filter[6][k[6]+w[6]];
       if(!z)continue;
       z&=filter[7][k[7]+w[7]]&filter[8][k[8]+w[8]];
       if(z)other(z,t.code);
    }
}
static void big(int j,int sum,int e){
    int r=int(slots.size())-j;
    if(e<r+8||sum*sum>(r+8)*e)return;
    if(!r){
       if(abs(sum)>72||sum%2)return;
       Key k=tracekey(8,j,true);++tuples;
       for(int h=1;h<=min(12,e/8);h++)if(!group[72+sum][h].empty())join(group[72+sum][h],k);
       return;
    }
    for(int b=-9;b<=9;b+=2){
        v[slots[j]]=b;
        big(j+1,sum-b,e-b*b);
    }
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    demand(argc>=2);ell=atoi(argv[1]);demand(!ell||(2<=ell&&ell<=18));
    init();small(0,0,0,0);
    int lo=argc>=3?atoi(argv[2]):-9,hi=argc>=4?atoi(argv[3]):9;
    demand(lo%2&&hi%2);
    for(int b=-9;b<=9;b+=2){
       if(!ell&&b!=-9)continue;
       v[0]=b;
       for(int t:{-1,1}){
           int sum=(t-b+(ell?18:0))/2;
           if((int(slots.size())-sum)%2)continue;
           int energy=(453-b*b-(ell?324:162))/2;
           // The first free position in the large half can be split between jobs.
           for(int h=lo;h<=hi;h+=2){
              v[slots[8]]=h;
              big(9,sum-h,energy-h*h);
              ++seq;
           }
       }
    }
    cout<<"done "<<ell<<" "<<lo<<" "<<hi<<" "<<seq<<" "<<tuples<<" "<<ways<<" "<<nontriv;
    for(auto n:passes)cout<<" "<<n;
    cout<<endl;
}
