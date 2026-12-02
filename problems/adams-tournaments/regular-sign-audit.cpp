// Recalculate all ordered-pair path counts from each starting vertex independently.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
unsigned bit(int i){return 1u<<i;}
int main(){
    string line;
    while(getline(cin,line)){
        istringstream in(line);
        int n,tested;string fraction,token;in>>n>>tested>>fraction>>token;
        if(n<3||n>19||token!="rows")return 1;
        vector<unsigned> g(n);
        for(int i=0;i<n;++i){
            in>>g[i];
            if((g[i]>>i&1) || __builtin_popcount(g[i])!=n/2)return 1;
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(g[i]>>j&1){
            if(g[j]>>i&1 || !(g[i]&~g[j]&~bit(j)))return 1;
        }
        for(unsigned s=1;s<bit(n)-1;++s)if(s&(s-1)){
            bool distinguish=false;
            for(int i=0;i<n && !distinguish;++i)if(!(s>>i&1))distinguish=(g[i]&s) && (g[i]&s)!=s;
            if(!distinguish)return 1;
        }
        vector<vector<array<int64_t,20>>> p(n,vector<array<int64_t,20>>(n));
        for(int start=0;start<n;++start){
            vector<int64_t> dp(static_cast<size_t>(n)*bit(n));
            dp[bit(start)*n+start]=1;
            for(unsigned s=bit(start);s<bit(n);++s)if(s&bit(start)){
                int length=__builtin_popcount(s)-1;
                for(unsigned vs=s;vs;vs&=vs-1){
                    int v=__builtin_ctz(vs);auto a=dp[s*n+v];
                    if(!a)continue;
                    if(length)p[start][v][length]+=a;
                    for(unsigned opts=g[v]&~s;opts;opts&=opts-1){
                        int w=__builtin_ctz(opts);dp[(s|bit(w))*n+w]+=a;
                    }
                }
            }
        }
        int64_t D4=0,D5=0;int negative=0,zero=0,positive=0;int64_t best=INT64_MIN,maxFour=INT64_MIN;int bestI=0,bestJ=0;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(g[i]>>j&1){
            int64_t gain=0,lost=0;
            for(int h=2;h<n;++h){gain+=p[i][j][h];lost+=p[j][i][h];}
            int64_t d=gain-lost;
            positive+=d>0;zero+=d==0;negative+=d<0;
            if(d>best){best=d;bestI=i;bestJ=j;}
            maxFour=max(maxFour,p[i][j][3]-p[j][i][3]);
            D4+=p[i][j][3]-p[j][i][3];D5+=p[i][j][4]-p[j][i][4];
            if(i==0 && j==1 && fraction!=to_string(d)+"/"+to_string(gain+lost))return 1;
        }
        int64_t four=n*(n-1)*(n-2)*(n-3)/24,diamonds=0;
        auto sign=[&](int u,int v){return (g[u]>>v&1)?1:-1;};
        for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)
            for(int c=b+1;c<n;++c)for(int d=c+1;d<n;++d){
                int pf=sign(a,b)*sign(c,d)-sign(a,c)*sign(b,d)+sign(a,d)*sign(b,c);
                diamonds+=pf*pf==9;
            }
        int64_t tr4=n*(n-1)*(2*n-3)+8*four-32*diamonds;
        if(8*D4!=3*n*(n-1)-tr4 || D5!=-four-8*diamonds)return 1;
        cout<<n<<" descending "<<negative<<" ties "<<zero<<" increasing "<<positive<<" best_delta "<<best
            <<" best_edge "<<bestI<<"->"<<bestJ<<" largest_length_four_delta "<<maxFour<<" length_four_sum "<<D4<<" length_five_sum "<<D5<<endl;
    }
}
