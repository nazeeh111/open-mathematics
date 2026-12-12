// Independent meet-in-the-middle. Use negative counts, all eight choices of
// conjugate factors, and a split into alternating cosets. No rotation quotient.
// The trace and finite-field input checks are separate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using Triple=array<int,3>;
struct Link {U fingerprint; int tuple,previous;};
struct Col {
    Triple n;
    int squares;
    int z[6];
};
static vector<Col> options[12];
static vector<int> heads;
static vector<Link> links;
static int p,offset,choice[6],need2;
static int firstrow[3][37], ix[37];
static long long hits,leaves;
void require_test(bool ok) {
    if(!ok){cerr<<"recheck failed\n";exit(1);}
}
void candidate(int evens,int odds) {
    ++hits;
    int b[3][37];
    for(int i=0;i<3;++i)b[i][0]=(i==2?-1:1);
    for(int j=1;j<37;++j) {
        int k=ix[j],code=k%2==0?evens:odds;
        const auto& n=options[k][(code>>(4*(k/2)))&15].n;
        for(int t=0;t<3;++t)b[t][j]=3-2*n[t];
    }
    // Direct CRT autocorrelation. An exact solution must never be discarded.
    for(int t=0;t<3;++t) for(int j=0;j<37;++j){
        int sum=0;
        for(int x=0;x<3;++x) for(int y=0;y<37;++y) {
            int z=(x+t)%3,w=(y+j)%37;
            sum+=b[x][y]*b[z][w]+firstrow[x][y]*firstrow[z][w];
        }
        if(sum!=((t||j)?-6:662))return;
    }
    cerr<<"unexpected projected solution\n";
    for(auto& row:b){for(int v:row)cerr<<v<<" ";cerr<<"\n";}
    exit(2);
}
static inline U fingerprint(int s,int t,int n,int a,int b,int c) {
    U h=(s*64+t)*256+n;
    for(int x:{a,b,c})h=(h*U(p)+(x+8*p)%p);
    // Collisions can only cause additional exact checks.
    h=(h^(h>>32))*0xd6e8feb86659fd93ULL;
    return (h^(h>>32))*0xd6e8feb86659fd93ULL;
}
template<int side>
void fill(int j,int s,int t,int n,int a,int b,int c,int tuple) {
    if(j>=12) {
        ++leaves;
        U h=fingerprint(s,t,n,a,b,c);
        auto& ref=heads[(h^(h>>32))&(heads.size()-1)];
        if(side==0){
            links.push_back({h,tuple,ref});
            ref=int(links.size())-1;
        }else{
            for(int i=ref;i>=0;i=links[i].previous)
                if(links[i].fingerprint==h)candidate(links[i].tuple,tuple);
        }
        return;
    }
    for(int u=0;u<(int)options[j].size();++u){
        const Col& v=options[j][u];
        int sg=1-2*side;
        fill<side>(j+2,s+sg*v.n[0],t+sg*v.n[1],n+sg*v.squares,
            a+sg*v.z[choice[0]],b+sg*v.z[choice[1]],c+sg*v.z[choice[2]],tuple|(u<<(2*(j-side))));
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int id,k,njobs=0;
    for(int n=0,x=1;n<36;++n,x=x*2%37) ix[x]=n%12;
    while(cin>>id>>k) {
        int a[12],y[12],e[12],w[2];
        for(int& v:a)cin>>v;
        for(int& v:y)cin>>v;
        cin>>p>>offset>>w[0]>>w[1];
        for(int& v:e)cin>>v;
        require_test(bool(cin));
        if(id!=atoi(argv[1]))continue;
        ++njobs;
        require_test(p>=149&&p<=33821257);
        // For an inert cube root take a different F_p-linear component.
        if(p%3==2){w[0]=2;w[1]=5;}
        int norm=0;
        for(int i=0;i<3;++i)for(int j=0;j<37;++j){
            int x=j?a[4*i+ix[j]%4]:(i?-1:3);
            firstrow[i][j]=x;norm+=x*x;
        }
        need2=((662-norm-3)/3+324)/4;
        int m=1;
        for(int j=0;j<12;++j){
            options[j].clear();
            for(int x=0;x<64;++x){
                int u=x/16,v=(x/4)%4,t=x%4;
                if(9-2*(u+v+t)!=y[j])continue;
                Col c{{u,v,t},u*u+v*v+t*t,{}};
                for(int l=0;l<6;++l) {
                    int h=(j+offset+4*(l/2)+6*(l%2))%12;
                    c.z[l]=int(((u-t)+int64_t(w[l%2])*(v-t))*e[h]%p);
                }
                options[j].push_back(c);
            }
            require_test(!options[j].empty()&&options[j].size()<=12);
            if(j%2==0)m*=int(options[j].size());
        }
        int len=1;
        while(len<2*m)len*=2;
        links.reserve(m);
        hits=leaves=0;
        for(int mask=0;mask<8;++mask){
            for(int i=0;i<3;++i)choice[i]=2*i+((mask>>i)&1);
            heads.assign(len,-1);
            links.clear();
            fill<0>(0,0,0,0,0,0,0,0);
            fill<1>(1,20,19,need2,1+w[mask&1],1+w[(mask>>1)&1],1+w[mask>>2],0);
        }
        cout<<"recheck "<<id<<" "<<k<<" "<<leaves<<" "<<hits<<" 0"<<endl;
    }
    return njobs?0:1;
}
