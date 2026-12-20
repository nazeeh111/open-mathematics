// Independently generate the contact diagrams and verify all supplied
// forests by components and explicit subsets, without calling the finder.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Edge=pair<int,int>;
using V=vector<int>;
int bit(int j){return 1<<j;}
int count1(unsigned j){return __builtin_popcount(j);}
void require(bool ok){if(!ok)throw runtime_error("forest certificate error");}

struct Family{
    int t,s,n;
    V caps;
    int a[12][12]{};
    int demand[12]{};
    set<string> pending;
    int records=0,words=0,exceptional[3]{};
    Family(int t_,int s_,V caps_):t(t_),s(s_),n(t_+int(caps_.size())),caps(caps_){}

    // Select a shore avoiding the last node. Each internal contact costs
    // one private vertex. A cut removes exactly the crossing contacts.
    bool permitted(const vector<Edge>& g) const{
        for(int w=1;w<bit(n-1);w++){
            int inside=(w&bit(t))?s:0,k=0;
            for(auto [i,j]:g){
                bool x=w&bit(i),y=w&bit(j);
                if(x&&y)inside++;
                if(x!=y && ++k>3)break;
            }
            if(k>=4)continue;
            int other=18-k-inside;
            if(inside>0 && other>0 && (k<3 || min(inside,other)>=3))return false;
        }
        return true;
    }

    void put(){
        if(t==8 && !s)
            for(int j=t+1;j<n;j++)
                if(lexicographical_compare(a[j],a[j]+t,a[j-1],a[j-1]+t))return;
        vector<Edge> g;string code;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            code+=char('0'+a[j][i]);
            for(int k=0;k<a[j][i];k++)g.push_back({i,j});
        }
        require(int(g.size())==18-s);
        if(permitted(g))require(pending.insert(code).second);
    }
    void deliver(int i,int j,int need,V& room){
        if(i==t){
            require(accumulate(room.begin(),room.end(),0)==0);
            put();return;
        }
        if(j==n){
            if(!need)deliver(i+1,t,i+1==t?0:demand[i+1],room);
            return;
        }
        for(int x=0;x<=min(room[j-t],need);x++){
            a[j][i]=x;room[j-t]-=x;
            deliver(i,j+1,need-x,room);
            room[j-t]+=x;
        }
    }
    void allocate(int i,int j,V& room){
        if(i==n){
            if(accumulate(room.begin(),room.end(),0)==accumulate(demand,demand+t,0))
                deliver(0,t,demand[0],room);
            return;
        }
        if(i==j){allocate(i+1,t,room);return;}
        for(int p=0;p<=min(room[i-t],room[j-t]);p++){
            room[i-t]-=p;room[j-t]-=p;
            a[i][j]=p;allocate(i,j+1,room);
            room[i-t]+=p;room[j-t]+=p;
        }
    }
    void complete(const V& g){
        fill(demand,demand+t,3);
        for(int j=0;j<t;j++)for(int i=0;i<j;i++)
            if((a[j][i]=(g[j]>>i)&1)){--demand[i];--demand[j];}
        for(int i=0;i<t;i++)require(demand[i]>=0);
        V slots=caps;
        allocate(t,t,slots);
    }
    int components(int mask,const vector<Edge>& g) const {
        int z[12]{};
        for(size_t i=0;i<g.size();i++)if(mask&bit(int(i))){
            auto [a,b]=g[i];
            z[a]|=bit(b);z[b]|=bit(a);
        }
        int rest=bit(n)-1,k=0;
        while(rest){
            int todo=rest&-rest;
            while(todo){
                int v=__builtin_ctz(todo);todo-=bit(v);
                rest&=~bit(v);
                todo|=rest&z[v];
            }
            ++k;
        }
        return k;
    }
    void validate(const string& code,istringstream& row) {
        require(pending.erase(code)==1);
        vector<Edge> e;
        int p=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            int k=code[p++]-'0';
            a[j][i]=a[i][j]=k;
            while(k--)e.emplace_back(i,j);
        }
        int m=int(e.size()),all=bit(m)-1;
        vector<unsigned> offered(bit(n));
        int f,last=0;
        string token;
        while(row>>token){
            size_t parsed=0;
            f=stoi(token,&parsed);
            require(parsed==token.size());
            require(0<f && f<=all && count1(f)==m-n+1);
            require(components(f,e)==n-count1(f) && components(all^f,e)==1);
            ++words;
            int h=0;
            V active;
            for(int j=0;j<m;j++){
                auto [x,y]=e[j];
                bool incident=s&&(x==t||y==t);
                if(f&bit(j))active.push_back(((bit(x)|bit(y))<<5)|(incident?bit(h):0));
                if(incident)h++;
            }
            // Expand the list of all possible joins in this forest.
            V values{0};
            for(int v:active){
                int k=int(values.size());
                for(int i=0;i<k;i++)values.push_back(values[i]^v);
            }
            for(int z:values)offered[z>>5]|=1u<<(z&31);
            last++;
        }
        require(last>0&&row.eof());
        records++;
        for(int w=0;w<bit(n);w++)if(!(count1(w)&1)){
            unsigned marks=offered[w];
            require(marks);
            if(!w){require(marks&1u);continue;}
            if(s==10){
                if(count1(w&15)==1){
                    for(int j=0;j<4;j++)require(marks&(1u<<bit(j)));
                }else require(count1(marks)>=5);
            }
            if(s!=5||count1(marks)>=(t==6?3:5))continue;
            require(count1(w)==2);
            int i=__builtin_ctz(w),j=31-__builtin_clz(w);
            require(a[i][j]==2);
            if(i!=t && j!=t){
                require(t==6&&j==7&&(marks&1u));
                exceptional[0]++;
            }else{
                require((t==6 && j==7)||(t==7 && i<t));
                int k=0;
                for(auto [x,y]:e)if(x==t || y==t){
                    if(x==i && y==j)require(marks&(1u<<bit(k)));
                    k++;
                }
                exceptional[t-5]++;
            }
        }
    }
    void report() const {
        require(pending.empty() && records);
        cout<<t<<' '<<s<<' '<<records<<' '<<words;
        for(int k:exceptional)cout<<' '<<k;
        cout<<'\n';
    }
};

int main(int argc,char**argv)try{
    require(argc==2);
    ifstream catalogue(argv[1]);
    vector<Family> families={
        {4,10,{4}},{6,5,{4,4}},{6,7,{4}},{7,5,{5}},{8,4,{4}},
        {8,0,{4,4,4}},{9,0,{4,5}},{10,0,{6}},{12,0,{}}
    };
    string line;
    while(getline(catalogue,line)){
        istringstream r(line);int n,m;char tag;
        require(bool(r>>tag>>n>>m) && tag=='R');
        V g(n);for(auto& v:g)require(bool(r>>v));
        for(auto& f:families)if(n==f.t)f.complete(g);
    }
    require(catalogue.eof());
    while(getline(cin,line)){
        istringstream r(line);
        int t,s;string code;
        require(bool(r>>t>>s>>code));
        int checks=0;
        for(auto& a:families)if(a.t==t&&a.s==s){
            a.validate(code,r);
            ++checks;
        }
        require(checks==1);
    }
    require(cin.eof());
    for(auto& a:families)a.report();
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
