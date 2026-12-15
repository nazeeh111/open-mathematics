// Generate optional, untrusted witnesses for the tests in Thin.lean.
// Input: factor bit masks followed by a rectangular table of factor ids.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <bitset>
using namespace std;

int main(){
    int d,n,l;
    cin>>d>>n>>l;
    assert(d>=2&&d<=9&&n>0&&l>0);
    vector<bitset<16807>> body(l),zone(l);
    for(int t=0;t<l;t++){
        int s;
        cin>>s;
        for(int j=0;j<s;j++){
            int x;cin>>x;
            assert(0<=x&&x<16807&&!zone[t][x]);
            body[t].set(x);
            int b[243]={},m=1;
            for(int k=1;k<16807;k*=7){
                int a=x/k%7;
                for(int u=0;u<m;u++){
                    b[u+m]=b[u]+k*((a+1)%7);
                    b[u+2*m]=b[u]+k*((a+6)%7);
                    b[u]+=a*k;
                }
                m*=3;
            }
            for(int y:b)zone[t].set(y);
        }
    }
    vector<array<int,9>> rows(n);
    vector<vector<int>> frequency(d,vector<int>(l));
    vector<vector<int>> index(d,vector<int>(l,-1)), names(d);
    for(int i=0;i<n;i++)for(int j=0;j<d;j++){
        int &v=rows[i][j];
        cin>>v;assert(cin&&0<=v&&v<l);
        ++frequency[j][v];
        if(index[j][v]<0){
            index[j][v]=int(names[j].size());
            names[j].push_back(v);
        }
    }
    vector<unsigned char> valid(l*l,2);
    vector<vector<unsigned char>> used(d,vector<unsigned char>(l*l));
    for(int i=0;i<n;i++)for(int u=0;u<i;u++){
        int best=0,p=-1;
        for(int j=0;j<d;j++){
            int a=rows[i][j],b=rows[u][j];
            if(used[j][a*l+b]){p=j;break;}
            int w=frequency[j][a]*frequency[j][b];
            if(w<=best)continue;
            if(valid[a*l+b]==2)
                valid[a*l+b]=valid[b*l+a]=(body[a]&zone[b]).none();
            if(valid[a*l+b]){best=w;p=j;}
        }
        assert(p>=0);
        int a=rows[i][p],b=rows[u][p];
        used[p][a*l+b]=used[p][b*l+a]=1;
    }
    for(int j=0;j<d;j++)for(int a:names[j]){
        for(int b:names[j])if(used[j][a*l+b])cout<<index[j][b]<<' ';
        cout<<'\n';
    }
}
