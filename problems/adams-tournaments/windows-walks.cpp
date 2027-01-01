// Independent check on the labelled finite examples.
// Subset inclusion-exclusion cancels all non-simple walks.
// Direct maximal-root enumeration checks the formula on selected tournaments.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I=__int128_t;
using Graph=vector<vector<int>>;
using Profile=array<long long,16>;
I C[16][16];
I simple[16][15][15];
static Graph example(int n) {
    Graph a(n, vector<int>(n));
    auto orient=[&](int i,int j){ assert(i!=j && !a[i][j] && !a[j][i]); a[i][j]=1; };
    orient(0,1);
    for(int u=2;u<n;++u) {
        int t=u-2;
        // 11: shortcuts are 0,4,7,8 in old numbering. 15: last seven.
        bool shortcut=n==11 ? (t==0||t==4||t>=7) : t>5;
        if(shortcut) { orient(0,u); orient(u,1); }
        else { orient(1,u); orient(u,0); }
        for(int v=u+1;v<n;++v) {
            int d=v-u;
            bool forward=n==11 ? (d!=2) : (d==1||d==3||d==7||d==8||d==9||d==11);
            if(forward) orient(u,v); else orient(v,u);
        }
    }
    return a;
}
static void include_exclude(const Graph &a) {
    int n=int(a.size());
    for(int l=0;l<=n;++l) for(int i=0;i<n;++i) for(int j=0;j<n;++j) simple[l][i][j]=0;
    for(int mask=1;mask<(1<<n);++mask) {
        int m=__builtin_popcount(mask), ids[15], d=0;
        for(int i=0;i<n;++i) if(mask>>i&1) ids[d++]=i;
        assert(m==d);
        long long walks[2][15][15]={};
        for(int i=0;i<m;++i) walks[1][i][i]=1;
        for(int l=2;l<=n;++l) {
            I coeff=l<m ? 0 : ((l-m)%2 ? -1:1)*C[n-m][l-m];
            for(int i=0;i<m;++i) for(int j=0;j<m;++j) {
                long long s=0;
                for(int k=0;k<m;++k) if(a[ids[k]][ids[j]]) s+=walks[(l-1)%2][i][k];
                walks[l%2][i][j]=s;
                if(coeff) simple[l][ids[i]][ids[j]]+=coeff*s;
            }
        }
    }
    for(int l=2;l<=n;++l) for(int i=0;i<n;++i) for(int j=0;j<n;++j) {
       assert(simple[l][i][j]>=0 && simple[l][i][j]<2000000000000LL);
       if(i==j) assert(simple[l][i][j]==0);
       if(l==2) assert(simple[l][i][j]==a[i][j]);
    }
}
static void direct_search(const vector<int> &row,int root,int v,int free_bits,int l,Profile &ans){
    if((row[v]>>root)&1) ++ans[l];
    for(int w=free_bits&row[v];w;w&=w-1) {
        direct_search(row,root,__builtin_ctz(w),free_bits^(w&-w),l+1,ans);
    }
}
static Profile direct_cycles(const Graph &a){
    int n=int(a.size()); Profile ans{}; vector<int> row(n);
    for(int v=0;v<n;++v) for(int u=0;u<n;++u) if(a[v][u]) row[v]|=1<<u;
    for(int root=n-1;root>=0;--root) direct_search(row,root,root,(1<<root)-1,1,ans);
    return ans;
}
static long long total(const Profile &p) { return accumulate(p.begin(),p.end(),0LL); }
static void entry(ifstream &f, const Profile &p,int n){
    long long w;
    f>>w; assert(f && w==total(p));
    for(int l=3;l<=n;++l) {f>>w;assert(f && w==p[l]);}
}
static void test(int n,ifstream &f) {
    Graph a=example(n);
    include_exclude(a);
    Profile base{};
    for(int l=3;l<=n;++l) {
        I closed=0;
        for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(a[i][j]) closed+=simple[l][j][i];
        assert(closed%l==0); base[l]=(long long)(closed/l);
    }
    assert(direct_cycles(a)==base);
    string t,r,h; int k;
    f>>t>>k>>r; assert(t=="n" && k==n && r=="rows");
    for(int i=0;i<n;++i) {
        int row=0;
        for(int j=n-1;j>=0;--j) row=2*row+a[i][j];
        f>>k; assert(k==row);
    }
    f>>t; assert(t=="base"); entry(f,base,n);
    for(const char* word : {"tail","head","returns","total"}) {f>>t; assert(t==word);}
    f>>t; assert(t=="by_length_3_to_"+to_string(n));
    int decreasing=0,tied=0,count=0,runnerup=0,rootreturns=0;
    long long best=total(base); int bu=-1,bv=-1;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(a[i][j]){
        int u,v,ret; f>>u>>v>>ret; assert(u==i&&v==j&&ret==simple[3][j][i]);
        ++count;
        Profile after=base;
        for(int l=3;l<=n;++l) after[l]+=(long long)(simple[l][i][j]-simple[l][j][i]);
        entry(f,after,n);
        decreasing+=total(after)<total(base); tied+=total(after)==total(base);
        if(total(after)<best){best=total(after);bu=i;bv=j;}
        if(i==0&&j==1) {
            rootreturns=ret;
            cout<<n<<" base "<<total(base)<<" root "<<i<<"->"<<j<<" after "<<total(after)<<" Delta "<<total(after)-total(base)<<" returns "<<ret<<" shortcuts "<<(long long)simple[3][i][j]<<" lengths";
            for(int l=3;l<=n;++l) cout<<" "<<after[l]-base[l];
            cout<<endl;
        } else runnerup=max(ret,runnerup);
        if(n==11||(i==0&&j==1)||(i==1&&j==3)) {
            swap(a[i][j],a[j][i]); assert(direct_cycles(a)==after); swap(a[i][j],a[j][i]);
        }
    }
    int d,z; f>>t>>d>>h>>z; assert(t=="decreasing"&&h=="tied"&&d==decreasing&&z==tied);
    assert(rootreturns>runnerup);
    cout<<"verified "<<count<<" runner-up "<<runnerup<<" decreasing "<<d<<" tied "<<z<<" best "<<bu<<"->"<<bv<<" after "<<best<<endl;
    if(n==15) {
        Profile delta{};
        for(int l=3;l<=n;++l) delta[l]=(long long)(simple[l][0][1]-simple[l][1][0]);
        Graph core;
        for(int i=2;i<n;++i) core.emplace_back(a[i].begin()+2,a[i].end());
        include_exclude(core);
        assert(delta[3]==1);
        for(int m=2;m<=13;++m){
            I words=0;
            for(int i=0;i<13;++i) for(int j=0;j<13;++j) words+=simple[m][i][j];
            assert(words==13*delta[m+2] && words>0);
        }
        cout<<"All 13 path-length identities checked."<<endl;
    }
}
int main(){
    C[0][0]=1;
    for(int i=1;i<=15;++i) {
        C[i][0]=1;
        for(int j=1;j<=i;++j) C[i][j]=C[i-1][j]+C[i-1][j-1];
    }
    ifstream f("windows-counts.txt"); assert(f);
    test(11,f); test(15,f);
    string extraneous; assert(!(f>>extraneous)&&f.eof());
}
