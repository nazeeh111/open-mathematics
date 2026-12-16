// Length-37 margins with H3 symmetry on just one side.
#include "sextic.hpp"
static Vec x;
static unsigned moves[13][217][205];
static U count0[8];
static int energy;
static Test dots9[4][1000];
static void init9(){
    for(int i=0;i<4;i++)for(int v=0;v<1000;v++){
        int x=v;
        Test& t=dots9[i][v];
        for(int j=0;j<3;j++){
           int u=(x%10)*2-9;x/=10;
           for(int k=0;k<6;k++){
               int q=(3*i+j+k)%12;
               t.x[k]+=cs[q]*u;t.y[k]+=sn[q]*u;
           }
        }
    }
}
static int idx9(int i){return (x[i]+10*x[i+1]+100*x[i+2]+999)/2;}
static bool bound9(){
   auto& a=dots9[0][idx9(0)];auto& b=dots9[1][idx9(3)];
   auto& c=dots9[2][idx9(6)];auto& d=dots9[3][idx9(9)];
   for(int k=0;k<6;k++){
      int r=a.x[k]+b.x[k]+c.x[k]+d.x[k]+1000000*x[12];
      int s=a.y[k]+b.y[k]+c.y[k]+d.y[k];
      if(1LL*r*r+1LL*s*s>1LL*25851000*25851000)return false;
   }
   return true;
}
static void margin(int p){
    ++count0[0];count0[1]+=p;
    if(!bound9())return;
    ++count0[2];
    K a{};
    for(int i=0;i<7;i++){
        int v=(i==6?668:0)-55-dot(x,x,rep[i]);
        need(v%4==0);a[i]=v/4;
    }
    U n=field(a);
    if(!n)return;
    ++count0[3];
    vector<U> ps;
    if(!factors(n,ps,false))return;
    ++count0[4];
    U last=0;int amt=0;
    for(U p:ps)if(p%37==1)amt++,last=p;
    if(!amt)return;
    ++count0[5];
    if(amt==1&&k37(last))return;
    ++count0[6];
    auto l=choices(a,ps);
    if(!eligible(l,int(l.size())-1,0,false))return;
    ++count0[7];
    for(int b:x)cout<<char('0'+(b+9)/2);
    cout<<' '<<n;
    for(U p:ps)cout<<' '<<p;
    cout<<'\n';
}
static void generate(int i,int p,int s,int n){
    if(i==12){
        if(12%p==0&&s==0&&n==0)margin(p);
        return;
    }
    int a=i?x[i-p]:-9;
    unsigned mask=moves[12-i][108+s][n]&(~0u<<((a+9)/2));
    while(mask){
        int e=__builtin_ctz(mask);
        int v=2*e-9;
        mask&=mask-1;
        x[i]=v;
        generate(i+1,v==a?p:i+1,s-v,n-v*v);
    }
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();init9();
    need(argc==2);
    energy=37+24*atoi(argv[1]);need(energy>=37&&energy<=613);
    moves[0][108][0]=1;
    for(int k=1;k<=12;++k)for(int s=9*(1-k);s<=9*(k-1);++s)
      for(int n=0;n<=204;++n)if(moves[k-1][108+s][n])
        for(int a=-9;a<=9;a+=2)if(n+a*a<=204)
            moves[k][108+s+a][n+a*a]|=1u<<((a+9)/2);
    for(int b:{-5,1,7}){
        x[12]=b;
        if(energy>=b*b)generate(0,1,(1-b)/3,(energy-b*b)/3);
    }
    cout<<"done "<<energy;for(U v:count0)cout<<' '<<v;cout<<endl;
}
