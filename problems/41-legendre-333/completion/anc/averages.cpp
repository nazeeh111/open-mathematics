#include <cstdio>
#include <cstdint>
#include <cstdlib>
using L=long long;
L mat[37][16],A[16][16][16],bound[16],test[18][19],limit[18],x[16]={1},count[17]={},total=0;
void need(bool x){if(!x)std::abort();}
void direct(){
    L d[37]={};
    for(int j=0;j<37;j++){
        for(int k=0;k<16;k++)d[j]+=mat[j][k]*x[k];
        if(d[j]<-45||d[j]>45||d[j]%5)return;
        d[j]/=5;
        bool fixed=j==0||j==1||j==2||j==4;
        if(fixed?d[j]!=0:d[j]%2==0)return;
    }
    L c[19]={};
    for(int i=0;i<37;i++)for(int j=0;j<19;j++)c[j]+=d[i]*d[(i+j)%37];
    for(int k=0;k<18;k++){
        L z=test[k][0]*c[0];
        for(int i=1;i<=18;i++)z+=2*test[k][i]*c[i];
        if(z>limit[k])return;
    }
    total++;
    for(int i=1;i<16;i++)printf("%lld%c",x[i],i==15?'\n':' ');
}
void extend(int k){
    count[k]++;
    if(k==16){direct();return;}
    L a=A[k][k][k],b=0,c=0;
    for(int i=0;i<k;i++){
        b+=2*x[i]*A[k][i][k];
        for(int j=0;j<k;j++)c+=x[i]*x[j]*A[k][i][j];
    }
    for(int z=-9;z<=9;z+=2)if(a*z*z+b*z+c<=bound[k]){
        x[k]=z;
        extend(k+1);
    }
}
void read(L&v,L max){need(scanf("%lld",&v)==1&&v>=-max&&v<=max);}
int main(){
    for(auto& row:mat)for(auto& v:row)read(v,100000000);
    for(int k=1;k<16;k++){
        read(bound[k],1LL<<32);
        L lim=0;
        for(int i=0;i<=k;i++)for(int j=0;j<=k;j++){read(A[k][i][j],1LL<<53);lim+=llabs(A[k][i][j]);}
        need(lim<(1LL<<59)/81);
    }
    for(int k=0;k<18;k++){
        read(limit[k],1LL<<49);
        for(auto& v:test[k])read(v,1LL<<27);
    }
    extend(1);
    fprintf(stderr,"final candidates %lld\nprefixes",total);
    for(auto n:count)fprintf(stderr," %lld",n);
    fprintf(stderr,"\n");
}
