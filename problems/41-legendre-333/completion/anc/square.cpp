// Integer verification using a new direction order, all-conjugate
// quadratic bound and modular square tests on both sides of the circle.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using I=long long;
static void need(bool ok){if(!ok)abort();}
static int rem(int x,int p){return (x%p+p)%p;}
static int power(int x,int k,int p){int v=1;while(k-->0)v=v*x%p;return v;}
struct Local{
    int field,coef[18][17],a[18],b[18],c[18];
    bool square[2000]={};
    void setup(int p,int s,int j,I f[][37]){
        need(p<2000&&p%37==1);
        for(int k=2;k*k<=p;k++)need(p%k!=0);
        field=p;
        for(int k=0;k<p;k++)square[k*k%p]=true;
        int r=p-1;
        while(r>1&&power(r,37,p)!=1)r--;
        need(r>1);
        for(int l=0;l<18;l++){
            int t=power(r,l+1,p);
            int T[37],S[37];
            for(int k=0;k<37;k++)T[k]=power(t,k,p);
            for(int k=0;k<37;k++)S[k]=(T[k]+T[(37-k)%37])%p;
            int u=rem(2-S[2*s],p);
            int v=S[1]-S[j];
            need(u);
            a[l]=rem(-1-v*v%p*power(4*u%p,p-2,p),p);
            b[l]=rem(-9*(S[1]+S[j]),p);
            c[l]=rem(344-81*u,p);
            for(int i=0;i<17;i++){
                I sum=0;
                for(int k=0;k<37;k++)sum+=f[i][k]*T[k];
                coef[l][i]=rem(int(sum%p),p);
            }
        }
    }
    bool pass(I *x)const{
        for(int i=0;i<18;i++){
            I m=0;
            for(int k=0;k<17;k++)m+=x[k]*coef[i][k];
            int y=rem(int(m%field),field);
            int h=((a[i]*y+b[i])%field*y+c[i])%field;
            if(!square[h])return false;
        }
        return true;
    }
};
struct Case{
    I f[17][37],d[17][17],x[17]={};
    int j,s,e;
    Local p,q;
    uint64_t n[5]={};
    void search(int i,I room){
        if(room<0)return;
        if(i==17){
            n[1]++;
            if(!p.pass(x))return;
            n[2]++;
            if(!q.pass(x))return;
            n[3]++;
            for(int r=0;r<37;r++){
                I v=0;
                for(int k=0;k<17;k++)v+=x[k]*f[k][r];
                if(llabs(v)>9||v%2==0)return;
            }
            n[4]++;
            fprintf(stderr,"survivor %d %d %d\n",j,s,e);
            return;
        }
        n[0]++;
        I base=0;
        for(int k=0;k<i;k++)base+=d[i][k]*x[k];
        int l=i?-9:1,r=i?9:1;
        for(int v=l;v<=r;v+=2){
            I diff=llabs(base+v*d[i][i])-(1+9*i);
            x[i]=v;
            search(i+1,room-(diff>0?diff*diff:0));
        }
    }
    void run(){
        for(auto& row:f)for(auto& v:row)need(scanf("%lld",&v)==1&&v>=-99&&v<=99);
        for(int i=0;i<17;i++){
            I z=0;
            for(int k=0;k<=i;k++){
                auto& v=d[i][k];
                need(scanf("%lld",&v)==1&&v>=-(1LL<<30)&&v<(1LL<<30));
                z+=llabs(v);
            }
            need(9*z<(1LL<<30));
        }
        p.setup(593,s,j,f);q.setup(149,s,j,f);
        search(0,36LL<<34);
        printf("%d %d %d",j,s,e);
        for(auto u:n)printf(" %llu",(unsigned long long)u);
        puts("");fflush(stdout);
    }
};
int main(){for(;;){Case a;if(scanf("%d%d%d",&a.j,&a.s,&a.e)!=3)break;a.run();}}
