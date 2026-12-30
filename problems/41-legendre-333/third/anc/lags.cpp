// Independent signed integer check of every cyclic lag. The two inputs
// use ordinary cyclic indices i=0,...,332 and literal signs.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;
int main(){
    ios::sync_with_stdio(false);
    string id,r,s;
    while(cin>>id){
        cin>>r>>s;
        assert(cin&&r.size()==333&&s.size()==333);
        int v[2][666];
        for(int k=0;k<2;k++){
            int total=0;
            for(int j=0;j<333;j++){
                char c=(k?s:r)[j];assert(c=='+'||c=='-');
                int a=c=='+'?1:-1;
                v[k][j]=v[k][j+333]=a;
                total+=a;
            }
            assert(total==1);
        }
        assert(v[0][0]==1);
        for(int i=1;i<333;i++)assert(v[0][i]==-v[0][333-i]);
        cout<<id;
        for(int t=0;t<333;t++){
            int a=0;
            for(int i=0;i<333;i++)a+=v[0][i]*v[0][i+t]+v[1][i]*v[1][i+t];
            cout<<" "<<a;
        }
        cout<<"\n";
    }
    assert(cin.eof());
}
