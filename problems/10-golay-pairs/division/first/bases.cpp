// Enumerate ordered pairs directly. The 8 simultaneous row-sign/alternation
// symmetries give a unique representative x[0]=y[0]=x[n-1]=1 at even n.
#include <iostream>
#include <cstdint>
#include <initializer_list>
#include <cassert>
using namespace std;
int x[32],y[32],n;
uint64_t visits[32], answers;
inline int lag(int t){
    int a=0;
    for(int i=0;i+t<n;++i) a+=x[i]*x[i+t]+y[i]*y[i+t];
    return a;
}
void gen(int i){
    visits[i]++;
    if(2*i==n){
        for(int t=n/2-1;t>0;--t) if(lag(t)) return;
        answers++;
        for(int s:{1,-1})for(int u:{1,-1})for(int v:{1,-1}){
            for(int j=0;j<n;++j) cout<<((u*(j%2?s:1)*x[j])>0?'+':'-');
            cout<<" ";
            for(int j=0;j<n;++j) cout<<((v*(j%2?s:1)*y[j])>0?'+':'-');
            cout<<"\n";
        }
        return;
    }
    // Test all 16 new endpoint choices. When this lag is computed
    // every entry in it is already known. No mirror rule is used.
    int k=n-1-i;
    for(int a:{1,-1})for(int b:{1,-1})for(int c:{1,-1})for(int d:{1,-1}){
        x[i]=a; y[i]=b; x[k]=c; y[k]=d;
        if(!lag(k)) gen(i+1);
    }
}
int main(){
    for(n=2;n<=26;n+=2){
        for(auto &i:visits)i=0;
        answers=0;
        x[0]=y[0]=x[n-1]=1; y[n-1]=-1;
        gen(1);
        cerr<<n<<": "<<answers*8<<", last stage "<<visits[n/2]<<"\n";
    }
}
