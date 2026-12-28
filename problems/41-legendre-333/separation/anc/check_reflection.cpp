// Independent length-nine check by enumerating possible partners by triples.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using T=array<int,3>;using W=array<int,9>;using K=array<int,5>;using U=uint64_t;
int energy(const T&a){int s=0;for(int h:a)s+=h*h;return s;}
K key(const W&a){
    K x{};
    for(int k=0;k<9;k++)for(int i=0;i<5;i++)x[i]+=a[k]*a[(k+i)%9];
    return x;
}
K other(K k){for(int i=0;i<5;i++)k[i]=(i==0?594:-74)-k[i];return k;}
T tots(W a){T t{};for(int i=0;i<9;i++)t[i%3]+=a[i];return t;}
T col(W a,int j){return {a[j],a[j+3],a[j+6]};}
map<int,vector<T>> classes;
void setup(){
    for(int i=-21;i<=21;i+=2)for(int j=-21;j<=21;j+=2){
        T t{i,j,1-i-j};
        if(energy(t)<=443)classes[energy(t)].push_back(t);
    }
}
struct Datum{
    T x;int e,d;
};
vector<Datum> options(int k,T a,int b,int sign,int bound){
    vector<Datum> ans;
    for(int i=-21;i<=21;i+=2)for(int j=-21;j<=21;j+=2){
        T c{i,j,b-i-j};
        if(abs(c[2])>21)continue;
        int d=0;for(int h=0;h<=2;h++)d+=abs(a[h]-sign*c[h]);
        if(d>bound||energy(c)>k-6)continue;
        ans.push_back({c,energy(c),d});
    }
    return ans;
}
int main(){
    setup();
    U symmetric=0,relevant=0,profiles=0,hits=0,seen[2]{},tests[2]{};
    for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2)
    for(int c=-21;c<=21;c+=2)for(int d=-21;d<=21;d+=2){
        int g=1-2*(a+b+c+d);
        if(abs(g)>21)continue;
        W u{g,a,b,c,d,d,c,b,a};K partner=other(key(u));
        if(partner[0]<9)continue;
        ++symmetric;
        T t=tots(u);
        int e=446-energy(t);
        if(!classes.count(e))continue;
        ++relevant;
        for(auto v:classes[e])for(int mode:{0,1}){
            int sign=1-2*mode,limit=20-2*mode;
            int sum=0;for(int i=0;i<3;i++)sum+=abs(t[i]-sign*v[i]);
            if(sum>limit)continue;
            ++profiles;
            vector<Datum> row[3];
            for(int i=0;i<3;i++)row[i]=options(partner[0],col(u,i),v[i],sign,limit);
            for(auto& x:row[0])for(auto& y:row[1]){
                if(x.d+y.d>limit||x.e+y.e>partner[0]-3)continue;
                for(auto& z:row[2]){
                    if(x.d+y.d+z.d>limit)continue;
                    ++seen[mode];
                    if(x.e+y.e+z.e!=partner[0])continue;
                    ++tests[mode];
                    W w{};
                    for(int j=0;j<=2;j++){w[3*j]=x.x[j];w[3*j+1]=y.x[j];w[3*j+2]=z.x[j];}
                    if(key(w)!=partner)continue;
                    ++hits;
                    printf("hit %d",mode);
                    for(int k:u)printf(" %d",k);
                    for(int k:w)printf(" %d",k);
                    printf("\n");
                }
            }
        }
    }
    printf("done");
    for(auto v:{symmetric,relevant,profiles,seen[0],seen[1],tests[0],tests[1],hits})printf(" %llu",(unsigned long long)v);
    printf("\n");
}
