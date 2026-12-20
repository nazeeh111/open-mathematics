// Independent calculation in a projective parameter on the circle.
// The field product used in the search is implemented by logarithms.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int N=1331,L=333;
using H=int64_t;
static void test(bool x){if(!x){cerr<<"invalid projective data\n";exit(2);}}
int lg[N],pw[2*N],inv[N],negative[N],eleven[N];
uint16_t add[N][N];
static int product(int a,int b){return a&&b?pw[lg[a]+lg[b]]:0;}
static int poly(int a,int b){
    int t[5]{};
    for(int i=0;i<3;i++,a/=11)for(int j=0,v=b;j<3;j++,v/=11)t[i+j]+=(a%11)*(v%11);
    for(int i=4;i>=3;i--){t[i-2]-=t[i];t[i-3]-=4*t[i];}
    int x=0;
    for(int i=2;i>=0;i--)x=11*x+(t[i]+1100)%11;
    return x;
}
static void setup(){
    int g=2;
    for(;g<N;g++){
        int d=0,x=1;
        do{pw[d++]=x;x=poly(g,x);}while(x!=1&&d<=N);
        if(d==N-1)break;
    }
    test(g<N);
    for(int i=0;i<N-1;i++){lg[pw[i]]=i;pw[i+N-1]=pw[i];}
    for(int a=0;a<N;a++){
        inv[a]=a?pw[N-1-lg[a]]:0;
        negative[a]=product(a,10);
        eleven[a]=a?pw[(11*lg[a])%(N-1)]:0;
        for(int b=0;b<N;b++){
            int x=a,y=b,c=0;
            for(int k=1;k<N;k*=11,x/=11,y/=11)c+=k*((x%11+y%11)%11);
            add[a][b]=c;
        }
        test(!add[a][negative[a]]&&(!a||product(a,inv[a])==1));
    }
}
static int twice(int x){int d=add[1][negative[product(x,x)]];return d?product(add[x][x],inv[d]):-1;}
static array<int,L> points(){
    // s -> (1+i*s)/(1-i*s). Choose the first element of exact order
    // 333 encountered by taking fourth powers.
    array<int,L> y{};
    for(int g=1;g<N;g++){
        int u=twice(g);if(u<0)continue;
        int v=twice(u);if(v<=0)continue;
        int i=1;
        for(;i<=333;i++){
            int w=y[i-1],d=add[1][negative[product(v,w)]];
            test(d);
            int z=product(add[v][w],inv[d]);
            if(!z)break;
            test(i<333);
            y[i]=z;
        }
        if(i==333)return y;
    }
    test(false);return y;
}
static int independent(int a,int b,int c,int d){
    return add[add[a][b]][add[c][d]];
}
static int base[L],even0[N][L],odd0[N][L];
static int kind;
static void evaluate(){
    auto domain=points();
    int u=(kind!=1),v=(kind!=0);
    for(int i=0;i<L;i++){
        int s=domain[i],s2=product(s,s),s3=product(s2,s),s4=product(s2,s2);
        int a=add[1][s2];
        int den=inv[product(a,a)];
        test(den);
        int re=add[1][negative[s4]];
        int im=product(9,add[s][s3]);
        base[i]=product(add[product(u,re)][product(v,im)],den);
        int w=product(independent(1,product(5,s2),s4,0),den);
        int z=product(add[product(7,s)][product(4,s3)],den);
        for(int h=0;h<N;h++){even0[h][i]=product(h,w);odd0[h][i]=product(h,z);}
    }
}
static int cosines[L][3][L];
static bool admissible[447];
static void init(){
    int scale,co[L];test(bool(cin>>scale)&&scale==25846028);
    for(int& x:co)test(bool(cin>>x));
    for(int i=1;i<=166;i++)for(int j=0;j<3;j++)for(int r=0;r<L;r++)
        cosines[i][j][r]=co[(i*r+111*j)%L];
    for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
        int c=1-a-b;
        int e=a*a+b*b+c*c;
        if(e<=446)admissible[446-e]=true;
    }
}
static H count0[10]{};
static bool spectral(const int* a){
    for(int h=166;h>0;h--){
        H v=0;
        for(int j=0;j<3;j++){
            int t=0;
            for(int i=0;i<L;i++)t+=a[i]*cosines[h][j][i];
            v+=H(t)*t;
        }
        if(2*v>3*H(25847000)*25847000)return false;
    }
    return true;
}
alignas(64) static unsigned char nonsquare[N][1344];
static void screen(const int* w,int a,int b){
    unsigned char negs[3][1344]{},z[N]{};
    int where[N][4];
    for(int j=0;j<L;j++){
        int r=negative[w[j]];
        test(z[r]<4);where[r][z[r]++]=j;
    }
    for(int t=0;t<3;t++){
        auto v=negs[t];
        // Add the indicators of nonsquares, counting the roots separately.
        for(int j=t;j<L;j+=9){
            auto x=nonsquare[w[j]],y=nonsquare[w[j+3]],u=nonsquare[w[j+6]];
            for(int k=0;k<1344;k++)v[k]+=x[k]+y[k]+u[k];
        }
    }
    ++count0[0];
    for(int k=0;k<N;k++){
        int m=z[k];++count0[m+1];
        int r=negs[0][k],s=negs[1][k],t=negs[2][k];
        if(r+s+t>167||r+s+t+m<166)continue;
        for(int i=0;i<1<<m;i++){
            int u[3]={111-2*r,111-2*s,111-2*t};
            for(int j=0;j<m;j++)if(i>>j&1)u[where[k][j]%3]-=2;
            int total=u[0]+u[1]+u[2];
            if(total!=1&&total!=-1)continue;
            ++count0[6];
            int e=0;for(int v:u)e+=v*v;
            if(e>446||!admissible[e])continue;
            ++count0[7];
            int signs[L],h[9]{};
            for(int j=0;j<L;j++)signs[j]=1-2*nonsquare[w[j]][k];
            for(int j=0;j<m;j++)signs[where[k][j]]=1-2*(i>>j&1);
            for(int j=0;j<L;j++)h[j%9]+=signs[j];
            int wgt=0;bool ok=true;
            for(int d:h){wgt+=d*d;if(abs(d)>21)ok=false;}
            if(!ok||wgt>585)continue;
            ++count0[8];
            if(spectral(signs)){
                ++count0[9];
                cout<<"record "<<a<<" "<<b<<" "<<k<<" "<<i<<" ";
                for(int d:signs)cout<<(total*d>0?'+':'-');
                cout<<"\n";
            }
        }
    }
}
int main(int argc,char** argv){
    auto start=clock();
    if(argc==2){
        test(string(argv[1])=="control");init();string row;
        while(cin>>row){
            test(row.size()==L);int a[L];
            for(int i=0;i<L;i++)a[i]=row[i]=='+'?1:-1;
            if(spectral(a))cout<<row<<"\n";
        }
        return 0;
    }
    test(argc==4);kind=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
    test(kind>=0&&kind<3&&0<=lo&&lo<hi&&hi<=N);
    setup();evaluate();init();
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        int u=add[i][j];nonsquare[i][j]=u&&lg[u]%2;
    }
    // Mark the entire orbit of the second coefficient. For a first
    // coefficient fixed only under the square of Frobenius, step by two.
    vector<bool> marked(N*N);
    H seen=0;
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(!marked[i*N+j]){
        int a=i,b=j,m=0;
        do{
            test(!marked[a*N+b]);marked[a*N+b]=true;m++;
            for(int h=0;h<1+(kind==2);h++){
                a=eleven[a];b=negative[eleven[b]];
            }
            if(kind==1){a=negative[a];b=negative[b];}
        }while(a!=i||b!=j);
        if(i<lo||i>=hi)continue;
        seen+=m;
        // Use the next member instead of the minimum.
        for(int h=0;h<1+(kind==2);h++){a=eleven[a];b=negative[eleven[b]];}
        if(kind==1){a=negative[a];b=negative[b];}
        int w[L];
        for(int k=0;k<L;k++)w[k]=add[base[k]][add[even0[a][k]][odd0[b][k]]];
        screen(w,a,b);
    }
    cout<<"checked "<<kind<<" "<<lo<<" "<<hi<<" "<<seen;
    for(H u:count0)cout<<" "<<u;
    cout<<endl;cerr<<(clock()-start)*1./CLOCKS_PER_SEC<<endl;
}
