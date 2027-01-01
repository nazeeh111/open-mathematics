// Screen the possible length-37 effects of a few nonconstant order-three orbits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Z=array<int,36>;
using Margin=array<int,37>;
using U=uint64_t;
static void need(bool x){if(!x){cerr<<"check failed\n";exit(2);}}
static int pw[36];
static U pass,singular,all,exam,possible;
template<int p,int w> struct Field{
    int inv[p]{},root[37]{};
    static int red(int x){int a=x%p;return a<0?a+p:a;}
    Field(){
        inv[1]=1;for(int j=2;j<p;j++)inv[j]=p-p/j*inv[p%j]%p;
        for(int j=1;j<p;j++)need(inv[j]*j%p==1);
        root[0]=1;
        for(int i=0;i<37;i++){
            int t=root[i];for(int k=0;k<9;k++)t=t*w%p;
            if(i==36)need(t==1&&root[1]!=1);else root[i+1]=t;
        }
    }
    // z is the minority pattern, modulo an invariant vector.
    // Return 0 to reject, -1 for indeterminate, 1 for a reconstructed margin.
    int reconstruct(const Z& z,Margin& out) const{
        int a[36]{},b[36]{};
        for(int j=0;j<36;j++)if(z[j])for(int i=0;i<36;i++)a[i]+=z[j]*root[pw[(i+j)%36]];
        int total=1;
        for(int i=0;i<6;i++){
            int e=red(a[i]-a[i+12]),f=red(a[i]-a[i+24]);
            int u=red(a[i+18]-a[i+30]),v=red(a[i+18]-a[i+6]);
            int d=red(u*f-v*e);
            int n=red(2*e*f%p*(u-v)),m=red(2*u*v%p*(f-e));
            if(!d)return (m||n)?0:-1;
            b[i]=n*inv[d]%p;b[i+18]=m*inv[d]%p;
            b[i+12]=red(b[i]-2*e);b[i+24]=red(b[i]-2*f);
            b[i+30]=red(b[i+18]-2*u);b[i+6]=red(b[i+18]-2*v);
        }
        for(int i=0;i<36;i++)total+=b[i];
        for(int j=0;j<37;j++){
            auto t=total;
            if(j){
                t=1;
                for(int i=0;i<36;i++)t=(t+b[i]*root[37-j*pw[i]%37])%p;
            }
            int r=red(t)*inv[37]%p;
            if(r>p/2)r-=p;
            if(abs(r)>9||r%2==0)return 0;
            out[j]=r;
        }
        return 1;
    }
};
static Field<30637,29> first;
static Field<26641,96> second;
static Field<21313,24> third;
static Field<17317,13> fourth;
static Field<15319,5> fifth;
static bool check(const Z& z, const Margin& a){
    int sum=0;for(auto x:a)sum+=x;
    if(sum!=1)return false;
    for(int j=0;j<36;j++)if(a[pw[j]]-a[pw[(j+12)%36]]!=2*(z[j]-z[(j+12)%36]))return false;
    Margin r{};
    for(int k=0;k<37;k++)for(int j=0;j<37;j++)r[k]+=a[j]*a[(j+k)%37];
    if(r[0]>613)return false;
    for(int j=0;j<37;j++)if(r[j]!=r[j*10%37])return false;
    return true;
}
static Z z;
static void test(int weight) {
    all++;
    for(int j=1;j<36;j++){
        for(int k=0;k<36;k++){
            if(z[k]>z[(j+k)%36])break;
            if(z[k]<z[(j+k)%36])return;
        }
    }
    exam++;
    Margin x{};
    int r=first.reconstruct(z,x);
    if(r<0)r=second.reconstruct(z,x);
    if(r<0)r=third.reconstruct(z,x);
    if(r<0)r=fourth.reconstruct(z,x);
    if(r<0)r=fifth.reconstruct(z,x);
    if(!r)return;
    if(r==1){
        possible++;
        if(!check(z,x))return;
        pass++;
    }else singular++;
    cout<<(r==1?"margin ":"ambiguous ")<<weight;
    for(auto v:z)cout<<" "<<v;
    if(r==1)for(auto v:x)cout<<" "<<v;
    cout<<"\n";
}
using L=array<int,3>;
static vector<L> letters[12];
static void rec(int k,int rem,int wt){
    if(!rem){test(wt);return;}
    for(int i=k;i<12;i++)for(int m=1;m<=rem;m++)for(const auto& v:letters[m]){
        if(!i){
            if(v[0]<max(v[1],v[2]))continue;
        }else if(max({v[0],v[1],v[2]})>z[0])continue;
        for(int j=0;j<3;j++)z[i+12*j]=v[j];
        rec(i+1,rem-m,wt);
        for(int j=0;j<3;j++)z[i+12*j]=0;
    }
}
int main(int argc,char** argv){
    need(argc==2);
    int k=atoi(argv[1]);
    need(1<=k&&k<=8);
    for(int j=0,h=1;j<36;j++,h=h*2%37)pw[j]=h;
    need(pw[12]==26&&pw[24]==10);
    for(int m=1;m<=k;m++){
        for(int j=0;j<=m;j++){
            L v{-j,0,m-j};
            do{letters[m].push_back(v);}while(next_permutation(v.begin(),v.end()));
        }
        need(int(letters[m].size())==6*m);
    }
    {
        int m=k;
        all=exam=pass=possible=singular=0;rec(0,m,m);
        cout<<"counts "<<m<<" "<<all<<" "<<exam<<" "<<possible<<" "<<pass<<" "<<singular<<endl;
        cerr<<m<<" "<<exam<<" "<<pass<<" "<<singular<<endl;
    }
}
