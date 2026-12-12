// Generate all possible H4-invariant projections at length 37.
// Input: cosines.txt. Output: least word for each rotation and the norm
// of the complementary power (after division by four) in the nonic field.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Big=__int128_t;
using Word=array<int,9>;
static int center,period[9],cl[37],perm[9][37],bound;
static Word letter;
static int countWord,countOrbit,countPower,nonpositive;

static void insist(bool ok){
    if(!ok){cerr<<"invalid order-four calculation\n";exit(2);}
}
static void print(Big q){
    if(q>=10)print(q/10);
    cout<<int(q%10);
}
static Big norm(){
    int a[37],t[37];
    for(int j=0;j<37;++j)a[j]=(1-(j?letter[cl[j]]:center))/2;
    for(int d=0;d<37;++d){
        t[d]=(d==0?167:0);
        for(int j=0;j<37;++j)t[d]-=a[j]*a[(j+d)%37];
    }
    // Multiply all nine decimations modulo z^37-1. Remove the constant
    // vector after each product, which is legal at a primitive root.
    Big v[37]={1};
    for(int k=0;k<9;++k){
        Big w[37]={};
        for(int i=0;i<37;++i)for(int j=0;j<37;++j)
            w[(i+j)%37]+=v[i]*t[perm[k][j]];
        for(int j=0;j<37;++j)v[j]=w[j]-w[36];
    }
    for(int j=1;j<37;++j)insist(v[j]==0);
    return v[0];
}
static void emit(){
    ++countWord;
    for(int d=1;d<9;++d){
        int i=0;
        while(i<9 && letter[i]==letter[(i+d)%9])++i;
        if(i<9 && letter[i]>letter[(i+d)%9])return;
    }
    ++countOrbit;
    for(int d=0;d<9;++d){
        int s=center*1000000;
        for(int j=0;j<9;++j)s+=letter[j]*period[(j+d)%9];
        if(abs(s)>bound)return;
    }
    Big q=norm();
    if(q<=0){++nonpositive;return;}
    ++countPower;
    cout<<center;
    for(int x:letter)cout<<" "<<x;
    cout<<" ";print(q);cout<<"\n";
}
static void listWords(int n,int sum,int energy){
    if(abs(sum)>9*(9-n)||energy<9-n||sum*sum>energy*(9-n))return;
    if(n==9){if(sum==0)emit();return;}
    for(int x=-9;x<=9;x+=2){
        letter[n]=x;
        listWords(n+1,sum-x,energy-x*x);
    }
}
int main(){
    int cs[333];
    insist(bool(cin>>bound) && bound==25846028);
    for(int& t:cs)insist(bool(cin>>t)&&abs(t)<=1000000);
    for(int i=0,j=1;i<36;++i,j=2*j%37){
        cl[j]=i%9;
        period[i%9]+=cs[9*j];
    }
    for(int k=0;k<9;++k)for(int i=0;i<37;++i)perm[k][i]=(i<<k)%37;
    for(center=-9;center<=9;center+=2)
        if((1-center)%4==0)listWords(0,(1-center)/4,(613-center*center)/4);
    cout<<"counts "<<countWord<<" "<<countOrbit<<" "<<countPower<<" "<<nonpositive<<"\n";
}
