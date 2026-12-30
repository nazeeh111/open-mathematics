// Quadratic equations in ternary variables. The same bit represents the
// same value of one equation in all three tables.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <string>
using namespace std;
using U=uint64_t;
constexpr int MAX=24,D=21;
struct Value{
    int x[D]{};
    void plus(const Value& y,int c=1){for(int i=0;i<D;i++)x[i]+=c*y.x[i];}
    U bits()const{
        U t=0;
        for(int i=0;i<D;i++)t|=U(1)<<(3*i+x[i]%3);
        return t;
    }
};
int n,m;
Value C,L[MAX],Q[MAX][MAX];
void read_value(Value& v){
    for(int i=0;i<m;i++){cin>>v.x[i];assert(cin&&v.x[i]>=0&&v.x[i]<=2);}
}
int size3(int k){int t=1;while(k--)t*=3;return t;}
struct Group{
    int start,length,count;
    vector<Value> part;
    Group(int s,int l):start(s),length(l),count(size3(l)),part(count){
        for(int u=0;u<count;u++){
            for(int i=0,a=u;i<l;i++,a/=3){
                int x=a%3;
                part[u].plus(L[i+s],x);
                for(int j=0,b=u;j<=i;j++,b/=3)part[u].plus(Q[i+s][j+s],x*(b%3));
            }
        }
    }
    void table(vector<U>& result, int s, int code,const Value& c,bool include)const{
        Value w[MAX];
        for(int j=0;j<length;j++)for(int i=0,a=code;a;i++,a/=3)w[j].plus(Q[s+i][start+j],a%3);
        vector<Value> v(count);v[0]=c;
        for(int j=0,r=1;j<length;j++,r*=3){
            for(int t=1;t<=2;t++)for(int k=0;k<r;k++){
                v[k+r*t]=v[k];v[k+r*t].plus(w[j],t);
            }
        }
        for(int i=0;i<count;i++){
            if(include)v[i].plus(part[i]);
            result[i]=v[i].bits();
        }
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    cin>>n>>m;assert(cin&&n>=1&&n<=MAX&&m>=1&&m<=D);
    read_value(C);
    for(int i=0;i<n;i++)read_value(L[i]);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)read_value(Q[i][j]);
    string end;cin>>end;assert(end=="end");
    const int a=min(n,5),b=min(n-a,6);
    Group A(0,a),B(a,b),Z(a+b,n-a-b);
    vector<U> y(A.count),w(B.count),v(A.count*B.count);
    for(int j=0;j<B.count;j++){
        A.table(y,B.start,j,Value{},false);
        copy(y.begin(),y.end(),v.begin()+j*A.count);
    }
    int lo=0,hi=Z.count;
    if(argc==3){lo=atoi(argv[1]);hi=atoi(argv[2]);}
    assert(0<=lo&&lo<=hi&&hi<=Z.count);
    int hits=0;
    for(int k=lo;k<hi;k++){
        Value c=Z.part[k];c.plus(C);
        A.table(y,Z.start,k,c,true);
        B.table(w,Z.start,k,Value{},true);
        for(int j=0;j<B.count;j++){
            U b=w[j];
            const U* row=v.data()+j*A.count;
            for(int i=0;i<A.count;i++){
                U t=row[i],u=y[i];
                // Three residues sum to zero just when they are all
                // equal or all different. Exactly then XOR equals OR.
                if((t^u^b)==(t|u|b)){
                    long long z=(1LL*k*B.count+j)*A.count+i;
                    for(int h=0;h<n;h++,z/=3)cout<<z%3;
                    cout<<"\n";hits++;
                }
            }
        }
    }
    cout<<"done "<<lo<<" "<<hi<<" "<<hits<<" "<<(hi-lo)*1LL*A.count*B.count<<endl;
}
