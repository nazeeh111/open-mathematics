// Second computation. Select the roles by subsets, remove translation
// at the last position, and solve linear images by column elimination.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Positions=array<int,18>;
using Value=array<int,4>;
int mod(int v){int a=v%37;return a<0?a+37:a;}
int inv(int v){for(int j=36;j>=1;j--)if(mod(v*j)==1)return j;abort();}
void need(bool b){if(!b)abort();}
int step(int i,int d){return i<9?(i+d)%9:9+(i+d)%9;}
struct Linear{
    Value piv[4]{};
    Positions lift[4]{};
    vector<Positions> kernel;
    void reduce(Value& v,Positions& t){
        for(int h=3;h>=0;--h)if(v[h]&&piv[h][h]){
            int a=v[h];
            for(int i=0;i<=h;i++)v[i]=mod(v[i]-a*piv[h][i]);
            for(int i=0;i<18;i++)t[i]=mod(t[i]-a*lift[h][i]);
        }
    }
    void add(Value v,Positions t){
        for(int& z:v)z=mod(z);
        reduce(v,t);
        for(int i=3;i>=0;i--)if(v[i]){
            need(!piv[i][i]);
            int a=inv(v[i]);
            for(int& n:v)n=mod(n*a);
            for(int& n:t)n=mod(n*a);
            piv[i]=v;lift[i]=t;return;
        }
        kernel.push_back(t);
    }
};
static int profile,m,nt,nr,keep,n0;
static Positions weights,role;
static void layout(){
    nt++;
    Linear shifts,products;
    for(int block:{0,9})for(int type=2*m-1;type>=0;--type){
        if(role[block+8]==type)continue;
        Positions col{};
        for(int i=block;i<block+9;i++)col[i]=role[i]==type;
        if(col==Positions{})continue;
        Value e{};
        for(int d=1;d<=4;d++)for(int i=block;i<block+9;i++){
            int j=step(i,d);
            e[d-1]+=weights[i]*weights[j]*(col[j]-col[i]);
        }
        shifts.add(e,col);
    }
    for(int r=m-1;r>=0;--r){
        Positions col{};
        col[r]=1;
        Value e{};
        for(int d=1;d<=4;d++)for(int i=0;i<18;i++){
            int j=step(i,d);
            if(role[i]/2==r)e[d-1]+=weights[j]*inv(weights[i])*(role[i]%2?-1:1);
            if(role[j]/2==r)e[d-1]+=weights[i]*inv(weights[j])*(role[j]%2?-1:1);
        }
        products.add(e,col);
    }
    need(products.kernel.empty()&&shifts.kernel.size()<=3);
    auto& B=shifts.kernel;
    int pow=1;
    for(size_t d=0;d<B.size();d++,pow*=37){
        for(int t=0;t<pow;t++){
            nr++;
            Positions p=B[d];int u=t;
            for(size_t j=0;j<d;j++,u/=37)
                for(int k=0;k<18;k++)p[k]=mod(p[k]+(u%37)*B[j][k]);
            Value residual{};
            for(int h=1;h<=4;h++){
                int v=0;
                for(int i=0;i<18;i++){
                    int j=step(i,h);
                    v+=weights[i]*weights[j]*(p[i]-p[j])*(p[i]-p[j]);
                }
                residual[h-1]=mod(v);
            }
            Positions second{};
            products.reduce(residual,second);
            if(residual!=Value{})continue;
            keep++;
            if(second==Positions{})n0++;
            int den=0;
            for(int h:{0,9})for(int j=h+8;j>=h;--j)p[j]=mod(p[j]-p[h]);
            for(int x:p)if(x){den=inv(x);break;}
            need(den);
            cout<<profile<<" ";
            for(int a:role)cout<<a;
            for(int a:p)cout<<" "<<mod(a*den);
            for(int j=0;j<m;j++)cout<<" "<<mod(second[j]*den*den);
            cout<<"\n";
        }
    }
}
int main(){
    for(profile=0;profile<6;profile++){
        nt=nr=keep=n0=0;
        int active=profile>=4;
        m=2+active;
        vector<int> small,large;
        for(int i=0;i<18;i++){
            need(bool(cin>>weights[i]));
            switch(abs(weights[i])){
                case 1: small.push_back(i);break;
                case 5: role[i]=2;break;
                case 11: large.push_back(i);break;
                case 13: role[i]=5;break;
                default:abort();
            }
        }
        need(small.size()==size_t(10+2*active)&&large.size()==size_t(4-active));
        for(unsigned v=0;v<(1u<<small.size());v+=2)if(__builtin_popcount(v)==5+active){
            for(int i=0;i<int(small.size());i++)role[small[i]]=v>>i&1;
            for(int t=0;t<(active?3:1);t++){
                for(int i=0;i<int(large.size());i++)role[large[i]]=active&&i==t?4:3;
                layout();
            }
        }
        cerr<<profile<<" "<<nt<<" "<<nr<<" "<<keep<<" "<<n0<<endl;
    }
}
