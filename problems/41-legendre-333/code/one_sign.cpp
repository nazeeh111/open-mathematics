// Signs invariant under 260 and h. Enumerate trits in decreasing
// significance, testing nine row sums and primitive powers.
// The seven final coefficients use a determinant in the real cubic ring.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Col=array<int,13>;
using Z=array<I,37>;
static void check(bool ok){if(!ok){cerr<<"invalid six-action data\n";exit(2);}}
static int co[333],site[9][37],cls[37],slot[37],power3[13],freq[3][18];
static void setup(){
    int bound;check(bool(cin>>bound)&&bound==25846028);
    for(int& x:co)check(bool(cin>>x));
    for(int i=0;i<333;i++)site[i%9][i%37]=i;
    cls[0]=12;
    for(int i=0,a=1;i<12;i++,a=2*a%37)
        for(int t=0,j=a;t<3;t++,j=10*j%37){cls[j]=i;slot[j]=t;}
    power3[0]=1;
    for(int i=1;i<=12;i++)power3[i]=3*power3[i-1];
    for(int g=0;g<3;g++){
        int n=0;
        bool used[333]{};
        for(int s=1;s<333;s++)if(gcd(s,333)==1&&!used[s]){
            check(n<18);freq[g][n++]=s;
            for(int u=0,k=s;u<3;u++,k=k*(10+111*g)%333)
               for(int f:{1,73,260,332}){
                   int j=f*k%333;
                   check(!used[j]);used[j]=true;
               }
        }
        check(n==18);
    }
}
static Z mul(const Z& x,const Z& y){
    Z a{};
    for(int j=0;j<19;j++){
        for(int i=0;i<37;i++)a[j]+=x[i]*y[(37+j-i)%37];
        if(j)a[37-j]=a[j];
    }
    return a;
}
static Z sub(const Z& x,const Z& y){
    Z z;for(int i=0;i<37;i++)z[i]=x[i]-y[i];return z;
}
// At s=eta+eta^{-1}, compute multiplication by q+us+v(s^2-2)
// in the basis 1,s,s^2. The determinant is the norm.
static Z norm3(const array<U,9>& neg){
    Z f[5];
    for(int r=0;r<5;r++)for(int j=0;j<19;j++){
        I v=(r==0&&j==0)?167:0;
        for(int k=0;k<9;k++){
            U a=neg[k],b=neg[(k+r)%9];
            v-=__builtin_popcountll(a&((b<<j)|(b>>(37-j))));
        }
        f[r][j]=f[r][(37-j)%37]=v;
    }
    Z q=sub(f[0],f[3]),u=sub(f[1],f[4]),v=sub(f[2],f[4]);
    Z a,b,c;
    for(int j=0;j<37;j++){
        a[j]=q[j]-2*v[j];b[j]=q[j]+v[j];c[j]=3*u[j]-v[j];
    }
    Z d0=sub(mul(b,b),mul(c,u));
    Z d1=sub(mul(u,b),mul(c,v));
    Z d2=sub(mul(u,u),mul(b,v));
    Z t=sub(mul(a,d0),mul(u,d2)),w=mul(v,d1);
    for(int j=0;j<37;j++)t[j]+=w[j];
    for(int j=0;j<37;j++)check(t[j]==t[j*10%37]);
    return t;
}
struct Contribution{
    array<int,9> rows{};
    array<int,36> z{};
    void put(int r,int j,int s,int g){
        int i=site[r][j];
        rows[r]+=s;
        for(int k=0;k<18;k++){
            int v=i*freq[g][k]%333;
            z[2*k]+=s*co[v];z[2*k+1]+=s*co[(v+111)%333];
        }
    }
};
static Contribution combine(const Contribution& a,const Contribution& b){
    Contribution t;
    for(int k=0;k<9;k++)t.rows[k]=a.rows[k]+b.rows[k];
    for(int k=0;k<36;k++)t.z[k]=a.z[k]+b.z[k];
    return t;
}
static bool allowed(const Contribution& a,const Contribution& b){
    for(int k=0;k<36;k+=2){
        I x=a.z[k]+b.z[k],y=a.z[k+1]+b.z[k+1];
        if(4*(x*x+x*y+y*y)>3*25847000LL*25847000LL)return false;
    }
    return true;
}
struct Trial{
    Col first,second;
    int g,id,n=0;
    array<int,9> total;
    int cols[12]{};
    Contribution terms[12][3]{},base;
    int lo[13][9]{},hi[13][9]{};
    U visits=0,retained=0;
    bool read(){
        if(!(cin>>id))return false;
        for(Col* c:{&first,&second})for(int& s:*c)check(bool(cin>>s)&&(abs(s)==1||abs(s)==3));
        check(bool(cin>>g)&&g>=0&&g<3);
        for(int& s:total)check(bool(cin>>s));
        return true;
    }
    int sign(int r,int j,int choice)const{
        int t=cls[j];
        if(r%3==0){
            int w=first[t],v=(w+4)%4==3?1:-1;
            return r==0?v:(w-v)/2;
        }
        int v=second[t];
        if(r%3==2)r=9-r;
        if(abs(v)==3)return v/3;
        if(!j){check(g==0&&total[r]%3);return (total[r]+23)%6==0?1:-1;}
        return r/3==(choice+g*slot[j])%3?-v:v;
    }
    void emit(int code){
        array<U,9> data{};
        array<int,9> sums{};
        for(int j=0;j<37;j++){
            int l=code/power3[cls[j]]%3;
            for(int r=0;r<9;r++){
                int s=sign(r,j,l);
                check(abs(s)==1);
                sums[r]+=s;
                if(s<0)data[r]|=U(1)<<j;
            }
        }
        check(sums==total);
        Z v=norm3(data);
        cout<<id<<" "<<code<<" "<<g;
        for(int j:{0,1,2,4,8,16,32})cout<<" "<<v[j];
        cout<<"\n";retained++;
    }
    void visit(int k,const Contribution& a,int code){
        int i=cols[k-1];
        for(int b=0;b<3;b++){
            const auto& h=terms[i][b];
            if(g==0){
                bool ok=true;
                for(int r:{1,4,7}){
                    int need=total[r]-a.rows[r]-h.rows[r];
                    if(need<lo[k-1][r]||need>hi[k-1][r]){ok=false;break;}
                }
                if(!ok)continue;
            }
            if(k>1)visit(k-1,combine(a,h),code+b*power3[i]);
            else{
                visits++;
                if(allowed(a,h))emit(code+b*power3[i]);
            }
        }
    }
    void run(){
        int lead=12;
        for(int i=0;i<12;i++)if(abs(second[i])==1){
            if(lead==12)lead=i;
            if(!g||i!=lead)cols[n++]=i;
        }
        for(int j=0;j<37;j++)for(int r=0;r<9;r++){
            int t=cls[j];
            if(!j||r%3==0||abs(second[t])==3||(g&&t==lead))
                base.put(r,j,sign(r,j,0),g);
            else for(int k=0;k<3;k++)terms[t][k].put(r,j,sign(r,j,k),g);
        }
        for(int i=0;i<n;i++)for(int r=0;r<9;r++){
            auto& z=terms[cols[i]];
            int l=z[0].rows[r],m=z[1].rows[r],t=z[2].rows[r];
            lo[i+1][r]=lo[i][r]+min({l,m,t});
            hi[i+1][r]=hi[i][r]+max({l,m,t});
        }
        for(int j=0;j<9;j++){
            int x=total[j]-base.rows[j];
            if(x<lo[n][j]||x>hi[n][j])return;
            if(g||j%3==0)check(x==lo[n][j]&&x==hi[n][j]);
        }
        if(n)visit(n,base,0);
        else{visits++;if(allowed(base,Contribution{}))emit(0);}
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);setup();
    U n=0,m=0,v=0;
    while(true){
        Trial t{};
        if(!t.read())break;
        t.run();n++;v+=t.visits;m+=t.retained;
    }
    check(cin.eof());
    cout<<"done "<<n<<" "<<v<<" "<<m<<"\n";
}
