// Integer lower bounds for the 14 free coordinates, then 18 linear comparisons.
#include <iostream>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I=int64_t;
I b[15][15], test[18][16], x[15]={}, visited[16]={};
I full,passed;
void step(int i,I room){
    ++visited[i+1];
    if(i<0){
        ++full;
        for(auto& t:test){
            I v=t[14];
            for(int j=0;j<14;j++)v+=x[j]*t[j];
            if(llabs(v)>t[15])return;
        }
        ++passed;
        for(int j=0;j<14;j++)cout<<x[j]<<(j==13?'\n':' ');
        return;
    }
    I suffix=0;
    for(int j=i+1;j<15;j++)suffix+=b[i][j]*x[j];
    // At most 5 per free coordinate, 1 for the constant.
    const I allowance=5*(14-i)+1;
    int l=i==14?1:-5,r=i==14?1:4;
    for(int v=l;v<=r;v++){
        I y=llabs(suffix+b[i][i]*v)-allowance;
        I cost=y>0?y*y:0;
        if(cost<=room){
            x[i]=v;
            step(i-1,room-cost);
        }
    }
}
int main(){
    I budget;
    if(!(cin>>budget)||budget!=36LL*(1LL<<36))return 1;
    for(auto& row:b){
        I s=0;
        for(I& a:row){if(!(cin>>a)||a<-(1LL<<29)||a>(1LL<<29))return 1;s+=llabs(a);}
        if(5*s>=(1LL<<29))return 1;
    }
    for(auto& row:test){
        I s=0;
        for(I& a:row){if(!(cin>>a)||a<-(1LL<<57)||a>(1LL<<57))return 1;s+=llabs(a);}
        if(s>=(1LL<<62)/5)return 1;
    }
    step(14,budget);
    cerr<<"Complete points "<<full<<" within linear bands "<<passed<<"\nPrefixes";
    for(int j=15;j>=0;j--)cerr<<' '<<visited[j];
    cerr<<'\n';
}
