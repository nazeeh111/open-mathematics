// Two exceptional rational Gram planes of rank three. The supports of
// X and the phased pair (Y,Z) are disjoint, with 8 and 27 entries.
// X has one + and seven - signs. Enumerate every support, modulo
// translation and common decimation; then solve twice over F5.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
#define test(p) do{if(!(p)){cerr<<"r5 fail "<<__LINE__<<endl;exit(2);}}while(0)
using U=uint64_t;
using Row=array<int,37>;
static int f(int x){return (x%5+5)%5;}
static int sign(int x){int u=f(x);return u<3?u:u-5;}
static int corr(const Row& a,const Row& b,int s){
    int n=0;for(int j=0;j<37;j++)n+=a[j]*b[(j+s)%37];return n;
}
static int step(int i){return i<0?i+37:i>=37?i-37:i;}
struct Linear{
    alignas(16) uint8_t a[40][32]{};
    int piv[32],who[29],r=0;
    void solve(int n){
        int inv[5]={0,1,3,2,4};
        fill(who,who+29,-1);
        for(int j=0;j<29&&r<n;j++){
            int i=r;
            while(i<n&&!a[i][j])i++;
            if(i==n)continue;
            if(i!=r)for(int k=0;k<32;k++)swap(a[r][k],a[i][k]);
            int m=inv[a[r][j]];
            for(int k=0;k<32;k++)a[r][k]=uint8_t(a[r][k]*m%5);
            for(int l=0;l<n;l++)if(l!=r&&a[l][j]){
                int q=5-a[l][j];
                for(int k=0;k<32;k++)a[l][k]=uint8_t((a[l][k]+q*a[r][k])%5);
            }
            piv[r]=j;who[j]=r;r++;
        }
    }
};
struct Part{
    U lo=0,hi=0;
    int sum=0;
    uint8_t num[29]{};
};
struct Job{
    Row X{},cs{};
    int open[29],freepos[29],m=0;
    U p3[32]{};
    Linear q;
    static inline bool bad(U x){
        // Each nibble is the sum of two residues 0..4. Exactly 2,3,7,8
        // are not 0 or a sign modulo 5.
        return ((((x>>1)&(~(x>>2)|x))|(x>>3))&0x1111111111111111ULL)!=0;
    }
    vector<Part> pieces(int a,int b,bool constant){
        int count=1;
        for(int i=a;i<b;i++)count*=3;
        vector<Part> out(count);
        for(int i=0;i<count;i++){
            Part& p=out[i];
            int t=i;
            for(int k=a;k<b;k++){
                int x=t%3-1;t/=3;
                p.num[freepos[k]]=f(x);p.sum+=x;
            }
            for(int l=0;l<q.r;l++){
                int x=constant?q.a[l][29]:0;
                for(int k=a;k<b;k++)x-=p.num[freepos[k]]*q.a[l][freepos[k]];
                int w=f(x);
                p.num[q.piv[l]]=w;
                if(l<16)p.lo|=U(w)<<(4*l);
                else p.hi|=U(w)<<(4*(l-16));
            }
        }
        return out;
    }
    U stats[16]{};
    int index;
    void restore(const Row& Y){
        Linear g;
        int ysum=0;for(int x:Y)ysum+=x;
        test(ysum==1);
        // For the negative choice of Y the skew system does not change.
        // Its two real right sides are reduced simultaneously.
        for(int s=1;s<=18;s++){
            int r=s-1,x=corr(Y,X,s),y=corr(X,Y,s);
            test((y-x)%5==0);
            for(int j=0;j<29;j++){
                int u=step(open[j]+s),v=step(open[j]-s);
                g.a[r][j]=f(Y[u]-Y[v]);
                g.a[r+18][j]=f(X[u]+X[v]);
            }
            g.a[r][29]=g.a[r][30]=f((y-x)/5);
            g.a[r+18][29]=f(4*cs[s]+x);
            g.a[r+18][30]=f(4*cs[s]-x);
        }
        for(int j=0;j<29;j++)g.a[36][j]=1;
        g.a[36][29]=f(-3);g.a[36][30]=f(-4);
        g.solve(37);
        test(g.r==29);
        for(int k=0;k<2;k++){
            int u=29+k;bool ok=true;
            for(int i=29;i<37;i++)if(g.a[i][u])ok=false;
            if(!ok)continue;
            stats[5+k]++;
            Row Z{},B=Y;int zsum=0,occupied=0;
            if(k)for(int& w:B)w=-w;
            for(int i=0;i<29;i++){
                int j=open[g.piv[i]],v=sign(g.a[i][u]);
                if(abs(v)>1||(v&&Y[j]&&v!=B[j])){ok=false;break;}
                Z[j]=v; zsum+=v;occupied+=bool(v||B[j]);
            }
            if(!ok)continue;
            stats[7+k]++;
            if(zsum!=-3-k||occupied!=27)continue;
            stats[9+k]++;
            for(int s=0;s<37;s++){
                int c=corr(X,B,s),d=corr(B,X,s),e=corr(B,Z,s),h=corr(Z,B,s);
                int M=-c+d-5*e+5*h;
                int R=8*corr(X,X,s)+10*(corr(B,B,s)+corr(Z,Z,s))+c+d
                      -2*(corr(X,Z,s)+corr(Z,X,s))-5*(e+h);
                test(M%5==0 && (R-334*(s==0))%5==0);
                if(M||R!=334*(s==0))ok=false;
            }
            if(!ok)continue;
            stats[11+k]++;
            cout<<"hit "<<index<<" "<<k;
            for(auto row:{X,B,Z})for(int z:row)cout<<" "<<z;
            cout<<endl;
        }
    }
    void run(const Row& x,int tag){
        index=tag;X=x;
        int count=0;
        for(int i=0;i<37;i++)if(!x[i])open[count++]=i;
        test(count==29);
        for(int s=1;s<=18;s++){
            cs[s]=corr(X,X,s);
            for(int j=0;j<29;j++)q.a[s-1][j]=f(x[step(open[j]+s)]-x[step(open[j]-s)]);
        }
        for(int j=0;j<29;j++)q.a[18][j]=1;
        q.a[18][29]=1;
        q.solve(19);
        stats[0]=1;
        for(int j=q.r;j<19;j++)if(q.a[j][29])return;
        for(int j=0;j<29;j++)if(q.who[j]<0)freepos[m++]=j;
        test(m+q.r==29&&m>=10&&m<=17);
        stats[1]=1;stats[13]=m;
        auto left=pieces(0,m/2,true),right=pieces(m/2,m,false);
        stats[2]=U(left.size())*right.size();
        for(auto& a:left)for(auto& b:right){
            if(bad(a.lo+b.lo)||bad(a.hi+b.hi))continue;
            stats[3]++;
            Row Y{};
            int sum=0;
            for(int j=0;j<29;j++){
                int v=sign(a.num[j]+b.num[j]);
                test(abs(v)<=1);
                Y[open[j]]=v;sum+=v;
            }
            if(sum!=1)continue;
            stats[4]++;
            restore(Y);
        }
    }
};
struct Necklace{
    int a[37]{},limit=0,lo=0,hi=0;
    U total[16]{};
    void visit(int i,int per,int left){
        if(left<0||left>37-i)return;
        if(i==37){
            if(36%per)return;
            test(per==36);
            int j=limit++;
            if(j<lo||j>=hi)return;
            Row x{};x[0]=1;
            for(int k=1,z=1;k<=36;k++,z=z*2%37)x[z]=-a[k];
            Job job{};job.run(x,j);
            for(int u=0;u<13;u++)total[u]+=job.stats[u];
            total[13]=max(total[13],job.stats[13]);
            return;
        }
        int s=a[i-per];
        for(int k=s;k<=1;k++){
            a[i]=k;
            visit(i+1,k==s?per:i,left-k);
        }
    }
};
int main(int argc,char** argv){
    test(argc==3);
    auto t=clock();
    Necklace n;n.lo=atoi(argv[1]);n.hi=atoi(argv[2]);
    n.visit(1,1,7);
    test(n.limit==231880&&0<=n.lo&&n.lo<n.hi&&n.hi<=n.limit&&int(n.total[0])==n.hi-n.lo);
    cout<<"test "<<n.lo<<" "<<n.hi;
    for(int k=0;k<14;k++)cout<<" "<<n.total[k];
    cout<<endl;
    cerr<<double(clock()-t)/CLOCKS_PER_SEC<<endl;
}
