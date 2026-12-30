// Independent count by two blocks of nine ternary digits, with no necklace recursion.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word=array<int,18>;

struct Half { int s=0; array<int,9> x; };
int main(){
    int c[333];
    for(int& v:c)cin>>v;
    assert(cin&&c[0]==1000000);
    vector<Half> halves[19];
    for(int i=0;i<19683;i++){
        int t=i;
        Half h;
        for(int& a:h.x){
            a=t%3-1;h.s+=a;t/=3;
        }
        halves[9+h.s].push_back(h);
    }
    long long labelled=0,orbits=0,hits=0;
    for(int d:{5,11}) for(int a:{-3,-1,1,3}){
        if((d-a)%4)continue;
        int u=(d-a)/4;
        for(int m=-9;m<=9;m++)if(u-m>=-9&&u-m<=9){
            const auto& l=halves[m+9];
            const auto& r=halves[u-m+9];
            labelled+=l.size()*r.size();
            for(const auto& x:l) for(const auto& y:r){
                if(y.x<x.x)continue;
                Word row;
                copy(x.x.begin(),x.x.end(),row.begin());
                copy(y.x.begin(),y.x.end(),row.begin()+9);
                bool min=true;
                for(int k=1;k<18;k++){
                    if(row[k]>row[0])continue;
                    int i=0;
                    while(i<18 && row[(k+i)%18]==row[i])++i;
                    if(i<18&&row[(k+i)%18]<row[i]){min=false;break;}
                }
                if(!min)continue;
                ++orbits;
                bool valid=true;
                for(int j=1;j<=18;j++){
                    int v=3000000*a;
                    int b=j;
                    for(int u:row){
                        v+=12*u*c[9*b];b=b*2%37;
                    }
                    if(v>44733500||v< -44733500){valid=false;break;}
                }
                if(valid){
                    ++hits;
                    cout<<a<<" ";
                    for(int i:row)cout<<i+1;
                    cout<<"\n";
                }
            }
        }
    }
    cout<<"total "<<labelled<<" "<<orbits<<" "<<hits<<"\n";
    assert(labelled==148413996&&hits==126360);
}
