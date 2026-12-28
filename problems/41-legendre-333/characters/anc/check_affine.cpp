// Compare projections at 111 under all affine units. Search for
// encounters within 32 sign changes without assuming a common shift.
#include <algorithm>
#include <array>
#include <iostream>
#include <cassert>
#include <numeric>
using namespace std;
using P=array<int,111>;
P V[50];
int cost[50][50][111]{};
int main(){
    for(auto& a:V)for(int& v:a)assert(bool(cin>>v)&&(abs(v)==1||abs(v)==3));
    int n=0,zero=0,small=0;
    for(int u=1;u<111;u++)if(gcd(u,111)==1){
        for(int a=0;a<50;a++)for(int b=0;b<50;b++){
            int& d=cost[a][b][u];d=33;
            for(int c=0;c<111;c++){
                int s=0;
                for(int i=0,j=c;i<111&&s<=64;i++,j=(j+u)%111)s+=abs(V[a][i]-V[b][j]);
                if(s>64)continue;
                if(a==b&&(u==1||u==10||u==100))assert(c==0);
                if(!s){
                    assert(a==b&&!c&&(u==1||u==10||u==100));
                    ++zero;
                }else assert(s>=60);
                if(a==b&&s>0&&(u==110||u==101||u==11)){
                    assert((a==11||a==13)&&!c&&s==60);
                }
                d=min(d,s/2);++small;
            }
        }
    }
    assert(zero==150);
    // The positions in an ordered template pair can be exchanged.
    // Reversal of the second row changes its multiplier from u to -u.
    int accepted=0,exceptional=0;
    for(int a=0;a<50;a+=2)for(int b=0;b<50;b++)for(int u=1;u<111;u++)if(gcd(u,111)==1){
        for(int v:{u,111-u}){
            int d=cost[a][b][u]+cost[a+1][b^1][v];++n;
            if(d>32)continue;
            assert(a==b&&(u==1||u==10||u==100));
            ++accepted;
            if(u==v)assert(d==0);
            else{
                assert((a==10||a==12)&&d==30);
                ++exceptional;
            }
        }
    }
    assert(accepted==81&&exceptional==6);
    cout<<"single "<<small<<" zero "<<zero<<" ordered "<<n<<" accepted "<<accepted<<" reversed "<<exceptional<<"\n";
}
