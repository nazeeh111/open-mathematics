#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
using I=long long;
void need(bool x){if(!x)abort();}
constexpr I scale=1LL<<19;
struct Test{
    I cut[18][18],coeff[17][17],x[17]={},count[6]={};
    int j,s,e;
    struct Field{
        int p,L[18][19],a[18],b[18],c[18],yes[224];
        int mod(int x)const{return (x%p+p)%p;}
        int power(int x,int n)const{int y=1;while(n){if(n&1)y=y*x%p;x=x*x%p;n>>=1;}return y;}
        void init(int q,int j,int s){
            p=q;
            for(int n=2;n*n<=p;n++)need(p%n!=0);
            int z=2;
            while(z<p&&power(z,37)!=1)z++;
            need(z<p);
            for(int u=0;u<p;u++)yes[u]=0;
            for(int u=0;u<p;u++)yes[u*u%p]=1;
            for(int r=1;r<=18;r++){
                auto t=[&](int m){int k=m*r%37;return (power(z,k)+power(z,37-k))%p;};
                for(int i=0;i<=18;i++)L[r-1][i]=t(i);
                int d=mod(2-t(2*s)),w=mod(t(1)-t(j));
                need(d!=0);
                a[r-1]=mod(-1-w*w%p*power(4*d%p,p-2));
                b[r-1]=mod(-9*(t(1)+t(j)));
                c[r-1]=mod(344-81*d);
            }
        }
        bool pass(const int* h)const{
            for(int r=0;r<18;r++){
                int v=h[0];for(int i=1;i<=18;i++)v+=h[i]*L[r][i];
                v=mod(v);
                if(!yes[mod((a[r]*v+b[r])*v+c[r])])return false;
            }
            return true;
        }
    } one,two;
    void check(){
        ++count[1];
        int h[19]={};h[1]=h[j]=-9;
        int l=0,total=0;
        for(int i=2;i<=18&&l<16;i++)if(i!=j){h[i]=int(x[l++]);total+=h[i];}
        need(l==16);
        if(j)h[0]=e+18-2*total;
        else h[18]=(e+9)/2-total;
        int w=h[j?0:18];
        if(abs(w)>9||w%2==0)return;
        int sq=h[0]*h[0];for(int i=1;i<=18;i++)sq+=2*h[i]*h[i];
        if(sq>453)return;
        ++count[2];
        for(auto& v:cut){
            I u=v[16];
            for(int i=0;i<16;i++)u+=x[i]*v[i];
            if(llabs(u)>v[17])return;
        }
        ++count[3];if(!one.pass(h))return;
        ++count[4];if(!two.pass(h))return;
        ++count[5];
        fprintf(stderr,"retained %d %d %d",j,s,e);
        for(int v:h)fprintf(stderr," %d",v);
        fprintf(stderr,"\n");
    }
    void search(int i,I room,int energy){
        ++count[0];
        if(i<0){check();return;}
        I a=coeff[i][16];
        for(int l=i+1;l<16;l++)a+=coeff[i][l]*x[l];
        for(int v=-9;v<=9;v+=2){
            if(v*v+i>energy)continue;
            I r=llabs(a+coeff[i][i]*v)-(9*(16-i)+1);
            I left=room-(r>0?r*r:0);
            if(left>=0){x[i]=v;search(i-1,left,energy-v*v);}
        }
    }
    void run(){
        for(auto& row:cut){
            I v=0;for(I& t:row){need(scanf("%lld",&t)==1 && llabs(t)<(1LL<<58));v+=llabs(t);}
            need(v<(1LL<<62)/9&&row[17]>0);
        }
        for(auto& row:coeff){
            I v=0;for(I& t:row){need(scanf("%lld",&t)==1&&llabs(t)<(1LL<<30));v+=llabs(t);}
            need(9*v<(1LL<<30));
        }
        one.init(149,j,s);two.init(223,j,s);
        I r=max<I>(0,llabs(coeff[16][16])-1);
        x[16]=1;
        I room=18*scale*scale-r*r;
        if(room>=0)search(15,room,j?64:105);
        printf("%d %d %d",j,s,e);for(I v:count)printf(" %lld",v);
        puts("");fflush(stdout);
    }
};
int main(){for(;;){Test a;if(scanf("%d%d%d",&a.j,&a.s,&a.e)!=3)break;a.run();}}
