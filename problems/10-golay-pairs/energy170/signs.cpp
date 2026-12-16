// Unnormalized supports of the two disjoint sign rows at n=2m.
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <algorithm>
#include <string>
using namespace std;
using U=uint64_t;
constexpr int N=512;
inline int rem(int x){return (x+2502)%5-2;}
struct filter {
    int n,L,h,s,dd;
    int C[N]{},D[N]{},W[N]{},active[N]{};
    int p[N]{},q[N]{};
    int nz[N], nn;
    U work=0, limit=0;
    vector<string> out;
    void run(int i) {
        if(++work>limit||out.size()>1000)return;
        if(i==L){
            string t;
            for(int j=0;j<n/2;j++)t+=C[j]?'1':'0';
            out.push_back(t);
            return;
        }
        bool in=i<s||!D[i-s];
        if(2*i>=L&&in!=bool(D[L-1-i]))return;
        if(i>=L-dd && !active[i%h] && in)return;
        // Convolution at the current site excluding the unknown W[i].
        int v=0,w=0;
        for(int j=0;j<nn&&nz[j]<=i;j++){
            int a=nz[j],b=W[i-a];
            v+=p[a]*b;w+=q[a]*b;
        }
        v=rem(v);w=rem(w);
        int k=i%h;
        int mx=in?1:0,mi=-mx;
        if(i>=L-dd){
            if((bool(v)!=in)||abs(v)==2)return;
            mx=mi=v;
        } else if(!active[k]) mi=mx; // choose the initial sign of this residue
        for(int a=mx;a>=mi;a-=2){
            int b=rem(a-v+w);
            if(abs(b)==2)continue;
            if(i+s>=L&&!b)continue;
            if(i*2>=L-1&&bool(b)!=(2*i==L-1?in:bool(C[L-1-i])))continue;
            int c=rem(a-v);
            if(c!=0)active[k]++;
            C[i]=a;D[i]=b;W[i]=c;
            run(i+1);
            if(c!=0)active[k]--;
        }
    }
};
#include <numeric>

int main(int argc,char**argv) {
    if(argc!=3)return 2;
    int n=stoi(argv[1]);
    if(n<6||n>=N||n%2)return 2;
    U lim=stoull(argv[2]);
    int s,a,g;
    while(cin>>s>>a>>g) {
        if(min({s,a,g})<1||s+a+g>=n/2||a==g)throw invalid_argument("range");
        for(int t:{2,-2})for(int e:{1,-1}) {
            filter f;
            f.n=n; f.s=s; f.h=gcd(a,g); f.dd=a+g; f.L=n-s;
            f.limit=lim;
            f.nn=3;
            f.nz[0]=min(a,g); f.nz[1]=max(a,g); f.nz[2]=a+g;
            f.p[a]=e; f.q[a]=-e; f.p[g]=t; f.q[g]=t;
            f.p[f.dd]=-t*e; f.q[f.dd]=t*e;
            f.run(0);
            bool full=f.work<=lim&&f.out.size()<=1000;
            if(full)for(auto& z:f.out)cout<<"hit "<<s<<' '<<a<<' '<<g<<' '<<z<<"\n";
            cout<<(full?"done ":"defer ")<<s<<' '<<a<<' '<<g<<' '
                <<t<<' '<<e<<' '<<f.work<<'\n';
        }
    }
}
