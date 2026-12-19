// A second enumeration. Join two partial integer words at the first
// position where cumulative energy reaches 10 (the last occupied site
// if it never reaches 10). States here are ordinary lists of residues.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Key=uint64_t;
using List=vector<int>;

List decode(const string& a){
    List x;
    for(char c:a){
        assert('A'<=c&&c<='I');
        x.push_back(c-'E');
    }
    assert(x.front()&&x.back()&&x.size()<32);
    return x;
}
struct Word{
    int cost=0;
    string a,b;
    void add(int i,int j){
        cost+=i*i+j*j;
        a+=char('E'+i);b+=char('E'+j);
    }
    void append(const Word& v){
        a.append(v.a.rbegin(),v.a.rend());
        b.append(v.b.rbegin(),v.b.rend());
        cost+=v.cost;
    }
};
Key encode(const List& s){
    Key k=0;
    for(int r:s)k=k*4+(r&3);
    return k;
}
struct Meet{
    List x,y;
    int idx,rev,n;
    unordered_multimap<Key,Word> rear;
    array<int,21> count{},primitive{},sol{};
    Meet(int id,int r,const string& a,const string& b):
        x(decode(a)),y(decode(b)),idx(id),rev(r),n(x.size()){
        if(r)reverse(y.begin(),y.end());
        assert(n==int(y.size()));
    }
    void verify(const Word& w){
        const int len=int(w.a.size()),e=w.cost;
        assert(e>0&&e<=20&&e%4==0);
        ++count[e];
        List lag(len),c(len+n-1);
        bool odd=false;
        for(int i=0;i<len;i++){
            int a=w.a[i]-'E',b=w.b[i]-'E';
            odd|=(a%2||b%2);
            for(int j=0;j<n;j++)c[i+j]+=a*x[j]+b*y[j];
            for(int j=0;j<=i;j++)lag[i-j]+=a*(w.a[j]-'E')+b*(w.b[j]-'E');
        }
        for(int val:c)assert(val%4==0);
        assert(e==lag[0]);
        bool good=odd&&count_if(lag.begin()+1,lag.end(),[](int a){return a!=0;})==0;
        primitive[e]+=odd;sol[e]+=good;
        if(e<=8||good)
            cout<<"row "<<idx<<" "<<rev<<" "<<e<<" "<<odd<<" "<<w.a<<" "<<w.b<<"\n";
    }
    void sides(bool left,const Word& w,const List& tail){
        if(!left){
            List r;
            for(auto p=tail.rbegin();p!=tail.rend();++p)r.push_back(-*p);
            rear.emplace(encode(r),w);
        }
        int budget=left?20:10;
        for(int i=-4;i<=4;i++)for(int j=-4;j<=4;j++){
            int q=i*i+j*j;
            if(w.cost+q>budget)continue;
            if(w.cost==0&&(q==0||(left&&(i<0||(i==0&&j<0)))))continue;
            int h=left?0:n-1;
            // Every coefficient already passed on this side is final.
            // At the joining site the opposite residual may be nonzero.
            bool extend=w.cost+q<=(left?9:10)&&
                (tail.front()+i*x[h]+j*y[h])%4==0;
            if(!extend&&(!left||!q))continue;
            List v=tail;
            for(int k=0;k<n;k++){
                int l=left?k:n-1-k;
                v[k]=(v[k]+i*x[l]+j*y[l])%4;
            }
            Key key=encode(v);
            if(left&&q){
                auto it=rear.equal_range(key);
                for(auto p=it.first;p!=it.second;++p){
                    int cost=w.cost+q;
                    if(cost+p->second.cost>20||(cost<10&&p->second.cost))continue;
                    Word whole=w;whole.add(i,j);whole.append(p->second);
                    verify(whole);
                }
            }
            if(extend&&key){
                v.erase(v.begin());v.push_back(0);
                Word next=w;next.add(i,j);
                sides(left,next,v);
            }
        }
    }
    void run(){
        sides(false,Word{},List(n));sides(true,Word{},List(n));
        for(int k=4;k<=20;k+=4)
            cout<<"count "<<idx<<" "<<rev<<" "<<k<<" "<<count[k]<<" "
                <<primitive[k]<<" "<<sol[k]<<"\n";
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    ifstream tab(argv[1]);assert(tab);
    string header,x,y;getline(tab,header);
    int w,len,id=0;
    while(tab>>w>>len>>x>>y){
        ++id;
        if(w!=16)continue;
        assert(len==int(x.size()));
        for(int r:{0,1})Meet(id,r,x,y).run();
    }
    assert(tab.eof()&&id==53);
}
