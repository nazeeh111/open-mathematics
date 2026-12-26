// A second order-nine test, by evaluating each factor at characters.
// Only field arithmetic modulo 1999 is used. Test equality of all five
// coordinates. Positives would require further checks.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Word=array<int,3>;
using Key=uint64_t;
using Pair=array<Word,2>;
using Quad=array<int,4>;
using Row=array<int,10>;
constexpr int P=1999,z=37,e=503;
static void check(bool b){if(!b)abort();}
static int power(int a,int k){
    int v=1;
    for(;k>0;k>>=1,a=a*a%P)if(k&1)v=v*a%P;
    return v;
}
// Digits 1,2,3 are positive units, and 4,5,6 their negatives.
static int unit(int i,int k){
    if(!i)return 0;
    int x=power(e,3*(i-1)*(k%9));
    return i<=3?x:P-x;
}
static int eval(Word w,int k){
    int s=0;
    for(int i=0;i<3;i++)s+=power(e,i*k)*unit(w[i],k);
    return s%P;
}
static Word move_word(Word w,int j){
    Word q{};
    for(int k=0;k<3;k++)if(w[k]){
        int l=((w[k]-1)*3+k)*j%9;
        q[l%3]=l/3+1+(w[k]>3?3:0);
    }
    return q;
}
static set<Pair> centers(){
    vector<Word> first,last;
    for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++){
        int w=!!a+!!b+!!c;
        if(w==2)first.push_back({a,b,c});
        if(w==3)last.push_back({a,b,c});
    }
    int total=0;
    set<Pair> C;
    for(auto u:first)for(auto v:last){
        bool ok=true;
        for(int i:{1,2,4})for(int a:{0,9}){
            int t=(eval(u,i)+a)*(eval(u,9-i)+a)+(eval(v,i)+a)*(eval(v,9-i)+a);
            if(t%P!=(a?167:5))ok=false;
        }
        if(!ok)continue;
        total++;
        Pair b{u,v};
        for(int j:{1,2,4,5,7,8}){
            b=min(b,Pair{move_word(u,j),move_word(v,j)});
            b=min(b,Pair{move_word(u,j),move_word(v,9-j)});
        }
        C.insert(b);
    }
    check(total==24&&C.size()==2);
    return C;
}
static vector<Row> lists[3];
static int r[10]={1,2,4,1,5,8,7,5,8,4};
static int a[10]={1,1,1,2,2,36,36,36,35,35};
static void build(int slot){
    for(int i=0;i<2401;i++){
        Quad l{};
        int q=0;
        for(int j=0,x=i;j<4;j++,x/=7){l[j]=x%7;q+=unit(l[j],1);}
        if(q%P!=(slot==0))continue;
        Row w{};
        for(int j=0;j<10;j++){
            int t=0,y=1;
            for(int k=0;k<36;k++,y=2*y%37)t+=power(z,a[j]*y)*unit(l[k%4],r[j]);
            w[j]=t%P*power(e,slot*r[j])%P;
        }
        lists[slot].push_back(w);
    }
    check(lists[slot].size()==(slot?175:136));
}
static vector<Key> keys(Word center,bool right){
    vector<Key> out;
    out.reserve(4165000);
    Row base{};
    for(int j=0;j<10;j++)base[j]=eval(center,r[j]);
    for(auto& b:lists[0])for(auto& c:lists[1]){
        Row x{};
        for(int i=0;i<10;i++)x[i]=base[i]+b[i]+c[i];
        for(auto& d:lists[2]){
            Key k=0;
            for(int h=0;h<5;h++){
                int y=(x[h]+d[h])*(x[h+5]+d[h+5])%P;
                if(right)y=(167+P-y)%P;
                k=P*k+y;
            }
            out.push_back(k);
        }
    }
    sort(out.begin(),out.end());
    return out;
}
int main(){
    check(power(z,37)==1&&power(e,9)==1&&power(e,3)!=1);
    for(int j=0;j<3;j++)build(j);
    for(auto [u,v]:centers()){
        auto L=keys(u,false),R=keys(v,true);
        size_t cut=0,found=0;
        for(Key k:L){
            while(cut<R.size()&&R[cut]<k)cut++;
            if(cut<R.size()&&R[cut]==k)found++;
        }
        for(int x:u)cout<<x;
        cout<<" ";
        for(int x:v)cout<<x;
        cout<<" "<<L.size()<<" "<<R.size()<<" "<<found<<endl;
    }
}
