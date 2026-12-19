// Mixed letters with a multiplier of order nine.
// Three four-tuples specify the noncentral orbits. The comparison
// rejects only if an exact coefficient of K1 is nonzero.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Digits=array<int,4>;
using Word=array<int,37>;
using Count=long long;
void require(bool a){if(!a){cerr<<"bad check in orbit enumeration\n";exit(2);}}
struct Pair{int x,y;};
const Pair values[]={{0,0},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
int phase(int a,int g){return a?1+(a-1)/3*3+(a-1+g)%3:0;}
// The unscaled coordinates in a three-term lag sum are at most 111
// in absolute value. Packing them in base 1024 preserves the zero test.
int contribution[7][7];
void table(){
    for(int i=0;i<7;i++)for(int j=0;j<7;j++){
        auto [a,b]=values[i];
        auto [c,d]=values[j];
        // (a + b*omega)^* (c + d*omega)
        contribution[i][j]=a*c+b*d-b*c+1024*(a*d-b*c);
    }
}
int norm(int a,int b){return a*a-a*b+b*b;}
Word expand(const Digits& x,int g,int c){
    Word w{};w[0]=c;
    int j=1;
    for(int k=0;k<36;k++,j=j*2%37)w[j]=phase(x[k%4],g*(k/4));
    return w;
}
int dot(const Word&a,const Word&b,int d){
    int z=0;
    for(int i=0;i<37;i++)z+=contribution[a[i]][b[(i+d)%37]];
    return z;
}
void run(int g){
    vector<Word> P,R,Z;
    for(int k=1;k<2401;k++){
        Digits d{};
        int u=k,a=0,b=0,first=0;
        for(int& x:d){
            x=u%7;u/=7;
            a+=values[x].x;b+=values[x].y;
            if(!first)first=x;
        }
        if(g||(!a&&!b)){
            if(first==1||first==4)R.push_back(expand(d,g,0));
            Z.push_back(expand(d,2*g,0));
        }
        int n=norm(1+9*a,9*b);
        if(n!=64&&n!=91&&n!=100)continue;
        auto v=d;
        for(int i=0;i<3;i++){
            rotate(v.begin(),v.begin()+1,v.end());
            if(v<d)break;
            if(i==2)P.push_back(expand(d,0,1));
        }
    }
    vector<vector<int>> rz(R.size(),vector<int>(Z.size()));
    for(size_t i=0;i<R.size();i++)for(size_t j=0;j<Z.size();j++)
        rz[i][j]=dot(R[i],Z[j],1);
    Count initial=0,one=0,two=0,all=0;
    vector<int> zp(Z.size());
    for(auto& p:P){
        Word s;for(int t=0;t<37;t++)s[t]=phase(p[t],2);
        for(size_t j=0;j<Z.size();j++)zp[j]=dot(Z[j],s,1);
        for(size_t i=0;i<R.size();i++){
            auto& r=R[i];int pr=dot(p,r,1);
            initial+=Z.size();
            for(size_t j=0;j<Z.size();j++){
                if(pr+rz[i][j]+zp[j]!=0)continue;
                ++one;
                auto& z=Z[j];
                int d=2;
                for(;d<=37;d++){
                    if(dot(p,r,d)+dot(r,z,d)+dot(z,s,d)!=0)break;
                    if(d==2)++two;
                }
                if(d>37)++all;
            }
        }
    }
    cout<<"orbits "<<g<<" "<<P.size()<<" "<<R.size()<<" "<<Z.size()
        <<" "<<initial<<" "<<one<<" "<<two<<" "<<all<<endl;
    require(initial==Count(P.size()*R.size()*Z.size())&&one>0&&all==0);
}
int main(){
    table();
    for(int g=0;g<3;g++)run(g);
}
