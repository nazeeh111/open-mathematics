// Small products of shifts of either orientation of the printed four rows.
// The first generator used is placed at shift zero.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
#include <ctime>
using namespace std;
using U=uint64_t;
using Words=array<U,4>;
static inline Words join(Words a,Words b){
    for(int i=0;i<4;i++)a[i]^=b[i];return a;
}
static inline int ones(U a){return __builtin_popcountll(a);}
template<bool four>
static inline int weight(Words a){
    if constexpr(!four){
        int t=ones(a[0])+ones(a[1])+ones(a[2]);
        return min(t,166-t);
    }else{
        int m=0;
        for(auto x:a){int j=ones(x);m+=min(j,41-j);}
        return m;
    }
}
static void check(bool b){if(!b)abort();}
static vector<int> bits(string s,int n){
    vector<int>a;
    for(char c:s){
        int i=c<='9'?c-'0':10+c-'A';check(0<=i&&i<16);
        for(int k=3;k>=0;k--)a.push_back((i>>k)&1);
    }
    check(int(a.size())>=n);
    while(int(a.size())>n){check(!a.back());a.pop_back();}
    return a;
}
template<bool four> static void verify(){
    constexpr int n=four?164:166;
    vector<Words> all;
    for(int r=0;r<4;r++){
        string s;check(bool(cin>>s));
        auto v=bits(s,n);
        for(int e:{1,-1})for(int t=0;t<n;t++){
            Words w{};
            for(int j=0;j<n;j++){
                int k;
                if constexpr(four)k=((j/41)^(t/41))*41+(t%41+e*(j%41)+41)%41;
                else k=(t+j*e+n)%n;
                int len=four?41:64;
                w[j/len]|=U(v[k])<<(j%len);
            }
            all.push_back(w);
        }
    }
    array<int,5> minimum={0,999,999,999,999};
    array<U,5> count{},hits{};
    // A common inversion lets the first generator have positive orientation.
    // Start with one row from the first type that occurs, translated to zero.
    for(int orientation=0;orientation<16;orientation+=2){
        vector<Words> t;
        for(int i=0;i<4;i++){
            int start=(2*i+((orientation>>i)&1))*n;
            for(int j=0;j<n;j++)t.push_back(all[start+j]);
        }
        int m=int(t.size());
        for(int i=0;i<m;i+=n){
            auto a=t[i];
            count[1]++;
            minimum[1]=min(minimum[1],weight<four>(a));
            for(int j=i+1;j<m;j++){
                auto u=join(a,t[j]);
                count[2]++;
                minimum[2]=min(minimum[2],weight<four>(u));
                for(int k=j+1;k<m;k++){
                    auto v=join(u,t[k]);
                    count[3]++;
                    minimum[3]=min(minimum[3],weight<four>(v));
                    count[4]+=m-1-k;
                    for(int l=k+1;l<m;l++){
                        int w=weight<four>(join(v,t[l]));
                        minimum[4]=min(minimum[4],w);
                        if(four&&w<=12){
                            check(j==i+41&&k==i+82&&l==i+123);
                            hits[4]++;
                        }
                    }
                }
            }
        }
    }
    for(int i=1;i<=4;i++){
        cout<<n<<" "<<i<<" "<<count[i]<<" "<<minimum[i]<<" "<<hits[i]<<endl;
        if(i<4)check(minimum[i]>12);
    }
    if(four)check(hits[4]==32);
    else check(minimum[4]>1);
}
int main(){verify<false>();verify<true>();}
