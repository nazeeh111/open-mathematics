// The exceptional energy 613 at length 37. Enumerate all invariant
// partners by residues modulo 3 and complete the last two letters exactly.
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Marg = array<int,13>;
using Last = array<int,2>;
int pos[37],rep[12],mark[13],order_idx[12];
int checked=0,patterns=0,answer=0;
vector<Last> last[3][3][37][163];
int red(int a){return (a%3+3)%3;}
int corr(const Marg& a,int d){
    int z=0;
    for(int i=0;i<37;i++)z+=a[pos[i]]*a[pos[(i+d)%37]];
    return z;
}
int target(int h){return (h&1)?-19:-15;}
void fill(Marg& y,int j,int sum,int cost){
    if(abs(sum)>9*(12-j)||cost<12-j||cost>81*(12-j))return;
    if(j==10){
        int a=order_idx[10],b=order_idx[11];
        for(auto v:last[mark[a]][mark[b]][sum+18][cost]){
            y[a]=v[0];y[b]=v[1];++checked;
            for(int h=0;h<6;h++)if(corr(y,rep[h])!=target(h))goto next;
            assert(corr(y,0)==613);
            cout<<"margin "<<y[12];
            for(int i=0;i<12;i++)cout<<" "<<y[i];
            cout<<"\n";++answer;
            next:;
        }
        return;
    }
    int k=order_idx[j];
    for(int a=-9;a<=9;a+=2)if(red(a)==mark[k]){
        y[k]=a;
        fill(y,j+1,sum-a,cost-a*a);
    }
}
void residues(int j,Marg& y){
    if(j<12){
        for(int d=0;d<3;d++){
            mark[j]=y[j]=d;
            residues(j+1,y);
        }
        return;
    }
    for(int h=0;h<6;h++)if(red(corr(y,rep[h])-target(h)))return;
    int s=0;
    for(int i=0;i<12;i++)s+=mark[i];
    for(int a:{-5,1,7}){
        if((1-a-3*s)%9)continue;
        ++patterns;
        Marg z{};z[12]=a;
        int p=0;
        // Residue zero has four lifts and the other two have three.
        for(int h:{1,2,0})for(int i=0;i<12;i++)if(mark[i]==h)order_idx[p++]=i;
        assert(p==12);
        fill(z,0,(1-a)/3,(613-a*a)/3);
    }
}
int main(){
    pos[0]=12;
    for(int k=0,j=1;k<36;k++,j=j*2%37){
        if(k<12)rep[k]=j;
        pos[j]=k%12;
    }
    for(int a=-9;a<=9;a+=2)for(int b=-9;b<=9;b+=2)
        last[red(a)][red(b)][a+b+18][a*a+b*b].push_back({a,b});
    Marg z{};z[12]=1;
    residues(0,z);
    cout<<"totals "<<patterns<<" "<<checked<<" "<<answer<<"\n";
}
