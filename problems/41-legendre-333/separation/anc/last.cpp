// Direct integer lifting in the last order-three cases on 37 columns.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Row=array<int,13>;
using Key=array<int,6>;
using U=uint64_t;
int ix[37];
int f(int s){return (s%3+3)%3;}
int weight(Row a){
    int n=0;for(int i=0;i<13;i++)n+=(i==12?1:3)*a[i]*a[i];
    return n;
}
void init(){
    fill(ix,ix+37,-1);
    ix[0]=12;
    int r=1;
    for(int i=0;i<36;i++){assert(ix[r]<0);ix[r]=i%12;r=2*r%37;}
    assert(r==1);
}
int inner(Row a,int h){
    int n=0;
    for(int j=0;j<37;j++)n+=a[ix[j]]*a[ix[(j+h)%37]];
    return n;
}
vector<Row> starts[2][729];
void list(int t,Row z){
    if(t<12){
        for(int s=-1;s<=1;s++){
            z[t]=s;
            list(t+1,z);
        }
        return;
    }
    for(int center=0;center<2;center++){
        z[12]=center;
        int n=0;
        for(int i=0;i<6;i++)n=3*n+f(inner(z,1<<i));
        starts[center][n].push_back(z);
    }
}
struct Count{
    Row x{},y{};
    Key needed{};
    int m,goal;
    vector<int> values[13];
    int rem[14]{},site[13]{};
    U bases=0,in_bounds=0,found=0;
    void fill_at(int i,int sum,int energy){
        if(!i){
            if(sum!=goal||energy!=0)return;
            ++in_bounds;
            for(int s=0;s<6;s++)if(inner(y,1<<s)!=needed[s])return;
            ++found;
            for(int j=0;j<37;j++)assert(inner(x,j)+inner(y,j)==334*(j==0)-9);
            cout<<"found "<<m;
            for(int j=0;j<37;j++)cout<<" "<<y[ix[j]];
            cout<<"\n";return;
        }
        i--;
        int t=site[i],w=t==12?1:3;
        for(int s:values[t]){
            int cost=w*s*s;if(cost+rem[i]>energy)break;
            y[t]=s;
            fill_at(i,sum+w*s,energy-cost);
        }
    }
    void run(int size,const int *a){
        m=size;int orig[37]{};
        for(int i=0;i<m;i++)orig[a[i]]+=i<(m+1)/2?1:-1;
        for(int j=0;j<37;j++){
            x[ix[j]]=orig[j];assert(orig[j]==orig[10*j%37]);
        }
        int k=0;
        for(int i=0;i<6;i++){
            needed[i]=-9-inner(x,1<<i);
            k=3*k+f(needed[i]);
        }
        goal=1-m%2;
        for(auto &r:starts[goal][k]){
            ++bases;
            for(int t=0;t<=12;t++){
                values[t].clear();
                for(int v=-9;v<=9;v++){
                    if(abs(x[t])+abs(v)>9||(x[t]+v)%2==0||f(v)!=f(r[t]))continue;
                    values[t].push_back(v);
                }
                sort(values[t].begin(),values[t].end(),[](int a,int b){return abs(a)<abs(b);});
                site[t]=t;
            }
            bool ok=true;
            for(auto &v:values)if(v.empty())ok=false;
            if(!ok)continue;
            sort(site,site+13,[&](int a,int b){return values[a].size()>values[b].size();});
            for(int i=0;i<13;i++){
                int z=site[i];rem[i+1]=rem[i]+(z==12?1:3)*values[z][0]*values[z][0];
            }
            fill_at(13,0,325-weight(x));
        }
        cout<<"done "<<m<<" "<<bases<<" "<<in_bounds<<" "<<found<<endl;
    }
};
int main(){
    init();list(0,Row{});
    int m;
    while(cin>>m){
        assert(1<=m&&m<=7);
        int v[7];for(int i=0;i<m;i++){cin>>v[i];assert(cin&&0<=v[i]&&v[i]<37);}
        Count t;t.run(m,v);
    }
    assert(cin.eof());
}
