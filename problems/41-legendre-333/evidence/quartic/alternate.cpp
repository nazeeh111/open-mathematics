// Independent enumeration of quartic products via polynomial arithmetic over F_11.
// Position zero for each row is on the second factor. Use intersection counts
// of the two negative supports for the circular tests.
#include <array>
#include <algorithm>
#include <numeric>
#include <cassert>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <vector>
#include <cmath>
#include <ctime>
using namespace std;

constexpr int p=11, n=333, K=5320, L=n*K, M=L+1;
using Elm=array<int,6>;
using Row=array<unsigned char,n>;

// Basis 1,u,...,u^5. u=g-7 solves (u^3-2u+4)^2 + 9u^4 =0.
Elm step(Elm a) {
    Elm b;
    const Elm f{16,-16,4,8,5,0};
    for(int j=0;j<6;++j)
        b[j]=(220+(j?a[j-1]:0)+7*a[j]-a[5]*f[j])%p;
    return b;
}
int code(Elm t) {
    int r=0;
    for(auto v:t)r=11*r+v;
    return r;
}
int plusKey(Elm a,Elm b) {
    for(int j=0;j<6;++j) a[j]=(a[j]+b[j])%p;
    return code(a);
}
Row table[K];
vector<int> firsts,seconds;
bool allowed(int i) { return i%1330!=0; }
void initialize() {
    vector<int8_t> phase(M,-1);
    vector<Elm> u(K),v(n);
    Elm x{1};
    for(int i=0;i<L;++i) {
        int j=code(x);
        assert(j>0 && phase[j]==-1);
        phase[j]=i%4;
        if(i<K)u[i]=x;
        if(i%K==0)v[i/K]=x;
        x=step(x);
    }
    assert(x==u[0]);
    vector<bool> seen(K);
    for(int i=1;i<K;++i) if(allowed(i)){
        seconds.push_back(i);
        if(!seen[i]){
            firsts.push_back(i);
            for(int j=i;!seen[j];j=(11*j)%K){
                seen[j]=seen[K-j]=true;
            }
        }
        for(int j=0;j<n;++j){
            int b=phase[plusKey(u[i],v[j])];
            assert(b>=0);
            table[i][j]=b;
        }
    }
    assert(firsts.size()==561 && seconds.size()==5316);
}
using B=uint64_t;
using Bits=array<B,6>;
struct Signs {
    Bits a{},b{};
    Signs()=default;
    Signs(int label,int offset,int k) {
        int t=offset;
        for(int i=0;i<n;i++){
            auto r=table[label][t];
            if(r==2||r==3) a[i/64]|=B(1)<<(i%64);
            if(r==1||r==2) b[i/64]|=B(1)<<(i%64);
            t+=k;if(t>=n)t-=n;
        }
    }
};
int sizeAt(const Bits& x,int h){
    B last=x[5]|(x[0]<<13);
    int total=__builtin_popcountll((last>>h)&x[5]);
    for(int i=4;i>=0;--i){
        total+=__builtin_popcountll((x[i]>>h | (x[i+1]<<(64-h))) & x[i]);
    }
    return total;
}
void job(int k,int lo,int hi) {
    assert(k>0&&k<n&&gcd(k,n)==1&&0<=lo&&lo<hi&&hi<=561);
    vector<Signs> rotations;
    for(int w=lo;w<hi;w++)for(int i=0;i<n;i++)
        rotations.emplace_back(firsts[w],i,1);
    array<B,8> reach{};
    B best=~B(0);
    vector<array<int,5>> records;
    for(int v:seconds){
        Signs y(v,0,k);
        Bits flip;
        for(int q=0;q<6;q++)flip[q]=y.a[q]^y.b[q];
        for(int c=0;c<int(rotations.size());c++) {
            const Signs& x=rotations[c];
            Signs z;
            int m=0,r=0;
            for(int q=0;q<6;++q){
                B d=flip[q]&(x.a[q]^x.b[q]);
                z.a[q]=x.a[q]^y.a[q]^d;
                z.b[q]=x.b[q]^y.b[q]^d;
                m+=__builtin_popcountll(z.a[q]);
                r+=__builtin_popcountll(z.b[q]);
            }
            ++reach[0];
            if(m<166||m>167||r<166||r>167)continue;
            ++reach[1];
            int h=1;
            while(h<=5 && sizeAt(z.a,h)+sizeAt(z.b,h)==m+r-167)++reach[++h];
            if(h<6)continue;
            // Direct independent evaluation on original signs, second factor translated.
            int alpha=firsts[lo+c/n],b=(n-c%n)*k%n;
            int bad=0;
            B score=0;
            Row t;
            for(int j=0;j<n;++j)t[j]=(table[alpha][j]+table[v][(k*j+b)%n])%4;
            int re=0,im=0;
            const int cosine[4]={1,0,-1,0};
            for(int f:t){re+=cosine[f];im+=cosine[(f+3)%4];}
            assert(abs(re)+abs(im)==1);
            for(int j=1;j<n;++j) {
                int e=1;
                for(int i=0;i<n;++i) e+=cosine[(4+t[i]-t[(i+j)%n])%4];
                assert(e%2==0 && (j>5||e==0));
                bad+=int(e!=0);score+=B(e*e/4);++reach[7];
            }
            records.push_back({alpha,v,b,bad,int(score)});
            best=min(best,score);
            if(!bad){
                cout<<"solution "<<k<<" "<<alpha<<" "<<v<<" "<<b<<"\n";
                for(auto a:t)cout<<(a<2?'+':'-');
                cout<<"\n";
                for(auto a:t)cout<<((a==1||a==2)?'-':'+');
                cout<<endl;exit(3);
            }
        }
    }
    cout<<k<<" "<<lo<<" "<<hi;
    for(B u:reach)cout<<" "<<u;
    cout<<" "<<best;
    for(auto a:records)for(int t:a)cout<<" "<<t;
    cout<<endl;
}
int main(int argc,char**) {
    initialize();
    if(argc>1){
        for(int l:seconds){
            cout<<l<<" ";
            for(int x:table[l])cout<<x;
            cout<<"\n";
        }
        return 0;
    }
    int k,lo,hi;
    while(cin>>k>>lo>>hi)job(k,lo,hi);
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
