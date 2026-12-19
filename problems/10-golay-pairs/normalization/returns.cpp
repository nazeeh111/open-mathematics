// First returns for the mod-4 convolution of two rows of total energy at most 20.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Bits{
    U a=0,b=0;
    Bits operator+(Bits r)const{return {a^r.a,b^r.b^(a&r.a)};}
    Bits operator-()const{return {a,a^b};}
    Bits shift()const{return {a>>1,b>>1};}
    int leading()const{return int((a&1)+2*(b&1));}
    bool zero()const{return !(a|b);}
};
Bits word(const string& t){
    Bits v;assert(t.size()<=31);
    for(int i=0;i<int(t.size());i++){
        int c=t[i]-'E';
        if(c&1)v.a|=U(1)<<i;
        if(c&2)v.b|=U(1)<<i;
    }
    return v;
}
struct Option{int x,y,c;Bits z;};
struct Trial{
    int index,rev,span;
    static constexpr int maxcost=20;
    Bits A,B;
    vector<Option> step[4];
    int x[640],y[640];
    U counts[21]{},constant[21]{},primitive[21]{};
    void init(const string& a,string b,int r,int t){
        if(r)reverse(b.begin(),b.end());
        A=word(a);B=word(b);index=t;rev=r;span=a.size()-1;
        assert(a.size()==b.size()&&a.front()=='F'&&!A.zero()&&!B.zero());
        for(int i=-4;i<=4;i++)for(int j=-4;j<=4;j++){
            int e=i*i+j*j;if(e>maxcost)continue;
            Bits v;
            for(int h=0;h<((i+4)%4);h++)v=v+A;
            for(int h=0;h<((j+4)%4);h++)v=v+B;
            step[(-v).leading()].push_back({i,j,e,v.shift()});
        }
        for(auto& v:step)sort(v.begin(),v.end(),[](Option a,Option b){return a.c<b.c;});
    }
    void emit(int i,int w,bool prim){
        cout<<"row "<<index<<" "<<rev<<" "<<w<<" "<<prim<<" ";
        for(int j=0;j<=i;j++)cout<<char('E'+x[j]);
        cout<<" ";
        for(int j=0;j<=i;j++)cout<<char('E'+y[j]);
        cout<<'\n';
    }
    void check(int i,int w){
        ++counts[w];
        assert(!(w%4));
        bool prim=false;
        for(int j=0;j<=i;j++)if((x[j]|y[j])&1)prim=true;
        if(w<=8)emit(i,w,prim);
        if(!prim)return;
        ++primitive[w];
        for(int k=i;k>0;k--){
            int c=0;
            for(int j=0;j<=i-k;j++)c+=x[j]*x[j+k]+y[j]*y[j+k];
            if(c)return;
        }
        ++constant[w];
        if(w>8)emit(i,w,true);
    }
    void extend(int i,Bits s,int w){
        assert(i<=20*(span+1));
        for(auto& r:step[s.leading()]){
            int cost=w+r.c;
            if(cost>maxcost)break;
            if(!i&&(!r.c||r.x<0||(!r.x&&r.y<0)))continue;
            x[i]=r.x;y[i]=r.y;
            Bits n=s.shift()+r.z;
            if(n.zero()){check(i,cost);continue;}
            if(cost<maxcost)extend(i+1,n,cost);
        }
    }
    void run(){
        extend(0,{},0);
        for(int j=4;j<=maxcost;j+=4)
            cout<<"count "<<index<<" "<<rev<<" "<<j<<" "<<counts[j]<<" "
                <<primitive[j]<<" "<<constant[j]<<'\n';
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    ifstream f(argv[1]);assert(f);
    string a,b,c;getline(f,c);int wt,n,i=0;
    while(f>>wt>>n>>a>>b){
        ++i;if(wt!=16)continue;
        assert(n==int(a.size())&&b.front()=='F');
        for(int r=0;r<2;r++){
            Trial q;
            q.init(a,b,r,i);q.run();
        }
    }
    assert(f.eof()&&i==53);
}
