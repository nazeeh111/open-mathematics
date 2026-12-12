// H_r x reflection on Z/9 for an individual row. Determine length-nine
// words having some partner, without imposing any symmetry on that partner.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Nine=array<int,9>;
using Tri=array<int,3>;

static int pairs(const Nine& x,int s){
    int c=0;
    for(int j=0;j<9;++j)c+=x[j]*x[(j+s)%9];
    return c;
}
static bool eligible(int v,int h){
    return (v-36+1)%(2*h)==0 || (v-36-1)%(2*h)==0;
}
static bool canonical(const Nine& x){
    for(int h:{2,4}){
        Nine y;
        for(int j=0;j<9;++j)y[j]=x[j*h%9];
        if(y<x)return false;
    }
    return true;
}
struct T {Tri v;int norm;};
vector<T> triples(int s){
    vector<T> out;
    for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
        int c=s-a-b,n=a*a+b*b+c*c;
        if(abs(c)<=21&&n<=579)out.push_back({{a,b,c},n});
    }
    return out;
}
static bool compatible(const Nine& x,const Tri& other){
    int n=594-pairs(x,0);
    auto aa=triples(other[0]),bb=triples(other[1]);
    vector<Tri> c[580];
    for(auto t:triples(other[2]))c[t.norm].push_back(t.v);
    int z[5];
    for(int h=1;h<=4;++h)z[h]=-74-pairs(x,h);
    for(auto a:aa)for(auto b:bb){
        int u=n-a.norm-b.norm;
        if(u<0||u>=580)continue;
        for(const auto& t:c[u]){
            Nine y={a.v[0],b.v[0],t[0],a.v[1],b.v[1],t[1],a.v[2],b.v[2],t[2]};
            int h=1;
            while(h<=4 && pairs(y,h)==z[h])++h;
            if(h==5)return true;
        }
    }
    return false;
}
int main(){
    const Tri totals[4]={{-11,-5,17},{-15,3,13},{-13,5,9},{-7,-3,11}};
    const int sing[4]={3,-5,11,-13};
    for(int h:{4,6}){
        set<Nine> out;
        for(int g=0;g<4;++g){
            int k=sing[g];
            for(int d=-21;d<=21;d+=2)for(int b=-21;b<=21;b+=2)for(int c=-21;c<=21;c+=2){
                int a=k-2*d,e=(1-k)/2-b-c;
                Nine x={a,b,c,d,e,e,d,c,b};
                if(!all_of(x.begin(),x.end(),[&](int v){return abs(v)<=21&&eligible(v,h);}))continue;
                if(pairs(x,0)>585 || !canonical(x))continue;
                if(compatible(x,totals[g]))out.insert(x);
            }
        }
        for(auto& w:out){
            cout<<h;for(int j=0;j<5;++j)cout<<" "<<w[j];cout<<"\n";
        }
    }
}
