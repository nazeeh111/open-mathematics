// Separate comparison at 37. Enumerate directed differences in triples.
// Determine the invariant summand of each Fourier coefficient by elimination.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
static void check(bool c){if(!c){cerr<<"margin audit failed\n";exit(2);}}
using R=array<int,36>;
using T=array<int,3>;
using M=array<int,37>;
using Int=uint64_t;
static int point[36],radius[12],K;
static R z;
static vector<T> alphabet[10];
static Int nr,kept,uncertain;
template<int P>struct Trial{
    int inv[P],root[37];
    R table[12][10][54];
    static int mod(int a){int r=a%P;return r<0?r+P:r;}
    void init(){
        for(int i=1;i<P;i++){
            inv[i]=(i==1?1:P-(P/i)*inv[P%i]%P);
            check(inv[i]*i%P==1);
        }
        root[0]=1;
        for(int w=2;w<P;w++){
            for(int j=1;j<37;++j)root[j]=w*root[j-1]%P;
            if(root[36]*w%P==1)break;
        }
        check(root[36]*root[1]%P==1);
        for(int i=0;i<12;i++)for(int r=1;r<=K;r++)
            for(int l=0;l<6*r;l++)for(int f=0;f<36;f++){
                int s=0;
                for(int d=0;d<3;d++)s+=alphabet[r][l][d]*root[point[(i+12*d+f)%36]];
                table[i][r][l][f]=mod(s);
            }
    }
    bool valid(const M& x)const{
        if(accumulate(x.begin(),x.end(),0)!=1)return false;
        for(int i=0;i<36;i++){
            int j=(i+24)%36;
            if(x[point[i]]-2*z[i]!=x[point[j]]-2*z[j])return false;
        }
        for(int j=0;j<=18;j++){
            int s=0,t=0;
            for(int k=0;k<37;k++){
                s+=x[k]*x[(j+k)%37];
                t+=x[k]*x[(10*j+k)%37];
            }
            if(s!=t||(!j&&s>613))return false;
        }
        return true;
    }
    // If r_i,s_i are transforms of z at a frequency and its negative,
    // then (r_i+u)(s_i+v) is constant over three frequencies. Solve
    // directly for u,v, including the factor 1/2 in the unknowns.
    int test(const R& f,M& x)const{
        int data[36],t=1;
        for(int i=0;i<6;i++){
            int a=f[i]%P,b=f[24+i]%P,c=f[12+i]%P;
            int A=f[18+i]%P,B=f[6+i]%P,C=f[30+i]%P;
            int p=A-B,q=a-b,r=mod(b*B-a*A);
            int u=B-C,v=b-c,w=mod(c*C-b*B);
            int y=mod(p*v-u*q),k=mod(r*v-w*q),l=mod(p*w-u*r);
            if(y==0)return (k||l)?0:-1;
            k=k*inv[y]%P;l=l*inv[y]%P;
            for(int j=i;j<36;j+=6){
                data[j]=(2*(f[j]+((j-i)%12?l:k)))%P;
                t+=data[j];
            }
        }
        for(int j=0;j<37;j++){
            int y=t;
            if(j){
                y=1;
                for(int k=0;k<36;k++)y=(y+data[k]*root[37-j*point[k]%37])%P;
            }
            x[j]=y%P*inv[37]%P;
            if(x[j]>P/2)x[j]-=P;
            if(x[j]%2==0||abs(x[j])>9)return 0;
        }
        return valid(x);
    }
    int slow(M& x)const{
        R a{};
        for(int j=0;j<36;j++)for(int f=0;f<36;f++)a[j]+=z[f]*root[point[(j+f)%36]];
        for(int& v:a)v=mod(v);
        return test(a,x);
    }
};
static Trial<10657> f;
static Trial<14653> a;
static Trial<7993> b;
static Trial<6661> c;
static Trial<4663> e;
static Trial<3331> g;
static vector<int> stabilizer,active;
static void leaf(const R& v){
    // Use the same block-first order as in place, including when
    // two nonzero blocks of the same radius can exchange positions.
    for(int i:stabilizer)for(int l=0;l<36;l++){
        int k=l/3+12*(l%3),n=(k+i)%36;
        if(z[n]<z[k])return;
        if(z[n]>z[k])break;
    }
    ++nr;
    M x{};
    int h=f.test(v,x);
    if(h<0)h=a.slow(x);
    if(h<0)h=b.slow(x);
    if(h<0)h=c.slow(x);
    if(h<0)h=e.slow(x);
    if(h<0)h=g.slow(x);
    if(h){
        if(h>0)kept++;else uncertain++;
        cout<<(h>0?"word":"unresolved");
        if(h>0)for(int p:x)cout<<" "<<p;
        else for(int s:z)cout<<" "<<s;
        cout<<"\n";
    }
}
static void place(int depth,const R& v){
    int i=active[depth],r=radius[i];
    for(int l=0;l<6*r;l++){
        const auto& t=alphabet[r][l];
        if(!depth&&(t>T{t[1],t[2],t[0]}||t>T{t[2],t[0],t[1]}))continue;
        for(int k=0;k<3;k++)z[i+12*k]=t[k];
        R next;
        for(int j=0;j<36;j++)next[j]=v[j]+f.table[i][r][l][j];
        if(depth+1==int(active.size()))leaf(next);else place(depth+1,next);
    }
}
static void shapes(int n,int left){
    if(n<12){
        for(int i=0;i<=left;i++){
            radius[n]=i;
            shapes(n+1,left-i);
        }
        return;
    }
    if(left)return;
    stabilizer.clear();active.clear();
    for(int i=1;i<12;i++){
        int j=0;
        while(j<12&&radius[j]==radius[(j+i)%12])j++;
        if(j<12&&radius[j]<radius[(j+i)%12])return;
        if(j==12)for(int k=0;k<3;k++)stabilizer.push_back(i+12*k);
    }
    for(int i=0;i<12;i++)if(radius[i])active.push_back(i);
    check(!active.empty()&&active[0]==0);
    z.fill(0);
    place(0,R{});
}
int main(int argc,char**argv){
    check(argc==2);K=atoi(argv[1]);check(K>0&&K<=8);
    for(int i=0,j=1;i<36;i++,j=j*2%37)point[i]=j;
    for(int r=1;r<=K;r++){
        for(int u=-r;u<=r;u++)for(int v=-r;v<=r;v++)
            if(max({abs(u),abs(v),abs(u+v)})==r){
                int m=min({0,u,u+v})+max({0,u,u+v});
                int med=2*u+v-m;
                alphabet[r].push_back({-med,u-med,u+v-med});
            }
        check(int(alphabet[r].size())==6*r);
    }
    f.init();a.init();b.init();c.init();e.init();g.init();
    shapes(0,K);
    cout<<"done "<<K<<" "<<nr<<" "<<kept<<" "<<uncertain<<endl;
}
