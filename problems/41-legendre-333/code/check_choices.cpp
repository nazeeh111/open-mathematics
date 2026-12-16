// Independent interval enumeration. Invert the floor inequality directly,
// check both endpoints in integers, and evaluate a different character.
// The input order of rows agrees with the certified Gram data.
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Z=int64_t;
using Piece=array<Z,4>;
static constexpr Z scale=65536,step=2*scale,rootPrime=1998000223;
static void need(bool b){if(!b){cerr<<"independent interval check failed\n";exit(2);}}
static Z floorDiv(Z a){
    if(a<0)return -1-((-1-a)/step);
    return a/step;
}
static Z root(Z n){
    need(n>=0&&n<Z(1)<<58);
    Z x=Z(sqrt(double(n)));
    while(x*x>n)--x;
    while((x+1)*(x+1)<=n)++x;
    return x;
}
static Piece read4(){
    Piece t;
    for(auto& x:t)need(bool(cin>>x)&&x>=0&&x<rootPrime);
    return t;
}
struct Walk{
    int dim,label,offset;
    Z nodes,leaves,matches;
    Piece base,b[36];
    Z mu[36][36]{},v[36],h[36],n[36];
    void final(){
        ++leaves;
        auto w=base;
        for(int j=0;j<dim;j++)for(int l=0;l<4;l++)w[l]+=n[j]*b[j][l];
        for(auto& x:w)x%=rootPrime;
        if((w[0]*w[1]+w[2]*w[3]-668)%rootPrime)return;
        ++matches;
        cout<<"hit "<<label<<" "<<offset;
        for(int i=0;i<dim;i++)cout<<" "<<n[i];
        cout<<"\n";
    }
    void visit(int j,Z left){
        if(j<0){final();return;}
        ++nodes;
        Z value=v[j],error=1;
        for(int k=j+1;k<dim;k++){
            value+=n[k]*mu[k][j];
            error+=abs(n[k]);
        }
        // floor(h b^2 / 2^32) <= L iff h b^2 <= (L+1) 2^32 - 1.
        Z width=error+root((((left+1)<<32)-1)/h[j]);
        Z low=-floorDiv(width+value),high=floorDiv(width-value);
        need(low>=-1000000&&high<=1000000);
        for(Z k=low;k<=high;k++){
            n[j]=k;
            Z r=abs(step*k+value)-error;
            Z loss=(r>0?r*r*h[j]>>32:0);
            need(loss>=0&&loss<=left);
            visit(j-1,left-loss);
        }
    }
    void run(){
        int m;
        need(bool(cin>>label>>dim>>m)&&dim>0&&dim<=36&&m>=0&&m<=4);
        for(int i=0;i<dim;i++){
            b[i]=read4();
            need(bool(cin>>h[i])&&h[i]>0&&h[i]<=100000000);
            for(int j=0;j<i;j++)need(bool(cin>>mu[i][j])&&abs(mu[i][j])<=10000000);
        }
        for(int i=0;i<m;i++){
            Z limit;
            need(bool(cin>>offset>>limit)&&limit>=0&&limit<=650*scale);
            base=read4();
            for(int j=0;j<dim;j++)need(bool(cin>>v[j])&&abs(v[j])<=100000000);
            nodes=leaves=matches=0;
            visit(dim-1,limit);
            cout<<"test "<<label<<" "<<offset<<" "<<nodes<<" "<<leaves<<" "<<matches<<"\n";
        }
    }
};
int main(){
    int count;
    need(bool(cin>>count)&&count>=0);
    for(int i=0;i<count;i++){Walk w;w.run();}
    int extra;need(!(cin>>extra)&&cin.eof());
}
