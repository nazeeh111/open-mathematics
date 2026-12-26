// Independent check of the weight-eight case. Normalize X by cyclic
// gaps. Solve for Y with the free positions taken in a different order.
// The remaining Z is obtained by division of cyclic polynomials, not
// by adjoining its support restrictions to the linear system.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
#define check(b) do { if(!(b)){ cerr << "failure at line " << __LINE__ << endl;exit(2); } }while(false)
constexpr int N=37;
using P=array<int,N>;
using V=array<int,7>;
using U=uint64_t;
static int res(int i){int x=i%5;return x<0?x+5:x;}
static int trit(int i){int x=res(i+2)-2;check(x>=-1&&x<=1);return x;}
static P rev(const P& a){
    P q=a;
    reverse(q.begin()+1,q.end());
    return q;
}
static P mul(const P& a,const P& b){
    int c[2*N]{};
    for(int i=0;i<N;i++)if(a[i])
        for(int j=0;j<N;j++)c[i+j]+=a[i]*b[j];
    P t{};
    for(int j=0;j<N;j++)t[j]=c[j]+c[j+N];
    return t;
}
static void reduce(P& a){for(int& x:a)x=res(x);}
static P inverse(const P& b){
    array<int,N+1> p{},q{};
    p[N]=1;p[0]=4;
    copy(b.begin(),b.end(),q.begin());
    P u{},v{};
    v[0]=1;
    int i=N,j=N-1;
    constexpr int inv[]={0,1,3,2,4};
    for(;;){
        while(j>=0&&!q[j])j--;
        check(j>=0);
        if(i<j){swap(i,j);swap(p,q);swap(u,v);}
        if(!j)break;
        int k=i-j,c=res(-p[i]*inv[q[j]]);
        for(int l=0;l<=j;l++)p[k+l]=(p[k+l]+c*q[l])%5;
        for(int l=0;l<N;l++)u[(l+k)%N]=(u[(l+k)%N]+c*v[l])%5;
        while(i>=0&&!p[i])i--;
        check(i>=0);
    }
    for(int& x:v)x=(x*inv[q[0]])%5;
    return v;
}
static U totals[6]{};
static void test(const P& X,const P& Y,const P& norm){
    P a=mul(rev(X),Y),g{},w{},d{},r{};
    for(int k=0;k<N;k++){
        int x=a[k],y=a[(N-k)%N];
        check((x-y)%5==0);
        d[k]=(x-y)/5;
        r[k]=4*norm[k]+x-167*(k==0);
        g[k]=res(2*x);
    }
    P c=mul(Y,r),e=mul(X,d);
    for(int k=0;k<N;k++)w[k]=res(c[k]-e[k]);
    // In F_5[C37], 2 X* Y Z = Y R - X D.
    P z=mul(inverse(g),w);
    reduce(z);
    P u=mul(rev(X),z),v=mul(rev(Y),z);
    for(int k=0;k<N;k++){
        check(res(u[k]+u[(N-k)%N]-r[k])==0);
        check(res(v[(N-k)%N]-v[k]-d[k])==0);
    }
    for(int j=0;j<N;j++)if(X[j]&&z[j])return;
    totals[4]++;
    for(int j=0;j<N;j++){
        int x=res(z[j]+2)-2;
        if(x==2||x==-2||(Y[j]&&x&&x!=Y[j]))return;
    }
    totals[5]++;
}
using Row=array<int,30>;
using Mask=array<U,4>;
static vector<Row> partial(const vector<Row>& a,int n,int f,int l){
    int m=1;
    for(int i=f;i<l;i++)m*=3;
    vector<Row> table(m);
    for(int k=f;k<l;k++){
        int q=1;
        for(int i=f;i<k;i++)q*=3;
        for(int j=0;j<q;j++){
            for(int r=0;r<n;r++){
                int x=table[j][r],u=a[r][k];
                table[q+j][r]=(x+u)%5;
                table[2*q+j][r]=(x+5-u)%5;
            }
        }
    }
    return table;
}
static void ycase(const P& X){
    totals[0]++;
    P norm=mul(rev(X),X);
    int pos[29],t=0;
    for(int i=0;i<37;i++){
        int j=13*i%37;
        if(!X[j])pos[t++]=j;
    }
    check(t==29);
    // Put the sum first, then skew equations starting with lag 18.
    vector<Row> a(19);
    a[0].fill(1);
    for(int h=1;h<=18;h++)for(int i=0;i<29;i++)
        a[h][i]=res(X[(pos[i]+19-h)%37]-X[(pos[i]+18+h)%37]);
    int n=0;
    for(;n<19;n++){
        int k=-1,l=-1;
        for(int j=n;j<29&&k<0;j++)for(int r=n;r<19;r++)
            if(a[r][j]){k=r;l=j;break;}
        if(k==-1)break;
        swap(pos[l],pos[n]);
        for(auto& w:a)swap(w[l],w[n]);
        swap(a[k],a[n]);
        while(a[n][n]!=1)for(int& x:a[n])x=(2*x)%5;
        for(int i=0;i<19;i++)if(i!=n&&a[i][n]){
            int s=5-a[i][n];
            for(int j=n;j<30;j++)a[i][j]=(a[i][j]+s*a[n][j])%5;
        }
    }
    for(int i=n;i<19;i++)check(!a[i][29]);
    check(n==19||n==18);
    vector<Row> b=partial(a,n,n,n+5),c=partial(a,n,n+5,29);
    totals[1]+=U(b.size())*c.size();
    Mask good[19][5]{};
    for(int i=0;i<n;i++){
        Mask mask[5]{};
        for(int j=0;j<int(b.size());j++)mask[b[j][i]][j/64]|=U(1)<<(j%64);
        for(int j=0;j<5;j++){
            int y=res(a[i][29]-j);
            for(int h=0;h<4;h++)
                good[i][j][h]=mask[y][h]|mask[(y+1)%5][h]|mask[(y+4)%5][h];
        }
    }
    for(int k=0;k<int(c.size());k++){
        Mask ok=good[0][c[k][0]];
        for(int j=1;j<n;j++){
            auto& f=good[j][c[k][j]];
            for(int h=0;h<4;h++)ok[h]&=f[h];
        }
        for(int h=0;h<4;h++)for(U o=ok[h];o;o&=o-1){
            int j=64*h+__builtin_ctzll(o);
            totals[2]++;
            P Y{};
            int sum=0;
            for(int l=0;l<n;l++){
                int x=trit(a[l][29]-c[k][l]-b[j][l]);
                Y[pos[l]]=x;sum+=x;
            }
            for(int l=n,b0=j,c0=k;l<29;l++){
                int& digit=(l<n+5)?b0:c0;
                int x=digit%3;
                digit/=3;if(x==2)x=-1;
                Y[pos[l]]=x;sum+=x;
            }
            if(sum==1){totals[3]++;test(X,Y,norm);}
        }
    }
}
static int lo,hi,count0=0;
static void visit(V& h,int i,int s){
    if(i==6){
        h[i]=s;
        V v=h;
        for(int j=1;j<7;j++){
            rotate(v.begin(),v.begin()+1,v.end());
            if(v<h)return;
        }
        int k=count0++;
        if(k<lo||k>=hi)return;
        P x{};x[0]=1;
        int j=1;
        for(int a:h){
            x[j]=-1;
            while(a--)j=j*2%37;
        }
        check(j==1);
        ycase(x);
        return;
    }
    for(int j=1;j<=s-6+i;j++){
        h[i]=j;
        visit(h,i+1,s-j);
    }
}
int main(int argc,char** argv){
    check(argc==3);
    lo=atoi(argv[1]);hi=atoi(argv[2]);
    check(lo>=0&&lo<hi&&hi<=231880);
    V h{};
    visit(h,0,36);
    check(count0==231880&&totals[0]==U(hi-lo));
    cout<<"gaps "<<lo<<" "<<hi;
    for(U n:totals)cout<<" "<<n;
    cout<<endl;
    cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
}
