// Full four-column classification. This program has no hypothesis
// about a third assignment. K3 is the one argument of the search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Word=array<int,37>;
static Word w;
static int table[333];
static uint64_t total,retained;
static int at(int t){return w[(t+37)%37];}
static int rightside(int t){
    return at(t)+at(1+t)+at(1-t)-at(2+t)-at(2-t)-at(4-t);
}
static bool power_test(){
    Word a=w;
    a[0]=a[1]=9;
    a[2]=a[4]=-9;
    // The integer table is a cosine enclosure at scale 10^6.
    // Work directly with complex root real parts in the correlation sum.
    int c[19]{};
    for(int j=0;j<19;j++)
        for(int i=0;i<37;i++)c[j]+=a[i]*a[(i+j)%37];
    for(int t=1;t<19;t++){
        int64_t q=int64_t(c[0])*1000000;
        for(int j=1;j<19;j++)q+=2LL*c[j]*table[9*(t*j%37)];
        if(q>668000000LL+36*650)return false;
    }
    return true;
}
static void visit(int j,int sum,int budget){
    int m=2*(17-j);
    if(budget<m||sum*sum>m*budget)return;
    if(!m){
        if(at(21)-at(-17)!=rightside(17)||at(22)-at(-18)!=rightside(18))return;
        ++total;
        if(!power_test())return;
        ++retained;
        cout<<"K";for(int u:w)cout<<" "<<u;
        cout<<"\n";
        return;
    }
    int d=rightside(j);
    if(d%2||abs(d)>18)return;
    for(int b=-9;b<=9;b+=2){
        int a=b+d;
        if(abs(a)>9)continue;
        w[37-j]=b;w[j+4]=a;
        visit(j+1,sum-a-b,budget-a*a-b*b);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int v=atoi(argv[1]),q;
    if(abs(v)>9||v%2==0||!(cin>>q)||q!=25846028)return 2;
    for(int& x:table)if(!(cin>>x))return 2;
    w[3]=v;visit(1,1-v,289-v*v);
    cout<<"done "<<v<<" "<<total<<" "<<retained<<"\n";
}
