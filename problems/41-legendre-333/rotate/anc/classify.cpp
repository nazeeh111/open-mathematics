// All pairs of length 111 fixed by j -> 10j and j -> -j.
// Work only with integer autocorrelations. In particular, check
// all candidate 37-point margins without a field-theoretic assumption.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using Three=array<int,3>;
using Six=array<int,6>;
using Key=array<int,7>;
using Table=array<Three,7>;
using Catalog=map<Key,vector<Table>>;
int bucket[37];
int sq(int x){return x*x;}
int size2(const Three& x){return sq(x[0])+sq(x[1])+sq(x[2]);}
int sum(const Three& x){return x[0]+x[1]+x[2];}
void axes(){
    fill(bucket,bucket+37,-1);
    bucket[0]=6;
    int j=1;
    for(int i=0;i<36;++i){
       assert(bucket[j]==-1);
       bucket[j]=i%6;
       j=2*j%37;
    }
    assert(j==1);
}
void totals(){
    vector<Three> choices;
    for(int i=-21;i<=21;i+=2)for(int j=i;j<=21;j+=2){
       int h=1-i-j;
       if(h<j||h>21)continue;
       Three t{i,j,h};
       if(size2(t)>443)continue;
       bool good=true;
       for(int x:t){
           bool ok=false;
           for(int c:{-3,-1,1,3})if((x-c)%12==0)ok=true;
           if(!ok)good=false;
       }
       if(good)choices.push_back(t);
    }
    int n=0;
    for(auto a:choices)for(auto b:choices)if(a<=b&&size2(a)+size2(b)==446){
        assert((a==Three{-11,1,11}&&b==Three{-9,-1,11}));++n;
    }
    assert(n==1);
    cerr<<"totals "<<choices.size()<<' '<<n<<endl;
}
struct Margins{
    map<Key,vector<Six>> seen;
    int words=0;
    void generate(Six row,int i,int s,int norm){
       if(norm+6-i>102)return;
       if(i<6){
          for(int a=-9;a<=9;a+=2){
             row[i]=a;generate(row,i+1,s+a,norm+a*a);
          }
          return;
       }
       if(s)return;
       ++words;
       int x[37]{};
       x[0]=1;
       for(int j=1;j<37;++j)x[j]=row[bucket[j]];
       Key g{};
       for(int d=0;d<7;++d)for(int j=0;j<37;++j)
           g[d]+=x[j]*x[(j+(d?1<<(d-1):0))%37];
       seen[g].push_back(row);
    }
    void verify(){
       generate({},0,0,0);
       int n=0;
       for(auto& a:seen){
          auto p=a.first;
          for(int h=0;h<7;++h)p[h]=(h?-18:650)-p[h];
          auto it=seen.find(p);if(it==seen.end())continue;
          for(auto u:a.second)for(auto v:it->second){
             for(int h=0;h<6;++h){
                assert(abs(u[h])==3&&v[h]==-u[h]&&u[h]==(h%2?-u[0]:u[0]));
             }
             ++n;
          }
       }
       cerr<<"margins "<<words<<' '<<seen.size()<<' '<<n<<endl;
       assert(n==2);
    }
};
int dot(const Three& a,const Three& b,int k){
    int p=0;for(int j=0;j<3;++j)p+=a[j]*b[(j+k)%3];
    return p;
}
int c(const Table& a,int k,int d){
    int u=0;
    for(int j=0;j<37;++j)u+=dot(a[bucket[j]],a[bucket[(j+d)%37]],k);
    return u;
}
struct Fill{
    int count=0;
    vector<Three> opts;
    Catalog labels;
    Fill(){
       for(int a=-3;a<=3;a+=2)for(int b=-3;b<=3;b+=2)
       for(int c=-3;c<=3;c+=2)if(a+b+c==3)opts.push_back({a,b,c});
       assert(opts.size()==10);
    }
    void add(Table& t,int i,int sign,Three left){
       if(i<6){
          for(auto a:opts){
             auto q=left;
             for(int j=0;j<3;++j)q[j]-=(t[i][j]=a[j]*sign);
             add(t,i+1,-sign,q);
          }
          return;
       }
       if(left!=Three{})return;
       Key k{};
       for(int j=0;j<7;++j)k[j]=c(t,0,j==6?0:1<<j);
       labels[k].push_back(t);++count;
    }
    void prepare(int side){
       Table t{};
       t[6]=side?Three{1,1,-1}:Three{3,-1,-1};
       add(t,0,side?-1:1,{-2,0,2});
       cerr<<"table "<<side<<' '<<count<<' '<<labels.size()<<endl;
    }
};
int main(){
    axes();totals();Margins().verify();
    Fill a,b;
    a.prepare(0);b.prepare(1);
    set<pair<Table,Table>> keep;
    int n=0;
    for(auto& g:a.labels){
        auto q=g.first;
        for(int i=0;i<7;++i)q[i]=(i==6?662:-6)-q[i];
        auto h=b.labels.find(q);if(h==b.labels.end())continue;
        for(auto x:g.second)for(auto y:h->second){
            ++n;
            for(int k=0;k<3;++k)for(int d=0;d<37;++d)
               assert(c(x,k,d)+c(y,k,d)==(k==0&&!d?662:-6));
            auto xy=make_pair(x,y);
            for(int i=0;i<3;++i){
                rotate(x.begin(),x.begin()+2,x.begin()+6);
                rotate(y.begin(),y.begin()+2,y.begin()+6);
                xy=min(xy,make_pair(x,y));
            }
            keep.insert(xy);
        }
    }
    cerr<<"normalized "<<n<<' '<<keep.size()<<endl;
    assert(n==27&&keep.size()==9);
    int id=0;
    for(auto& p:keep){
        cout<<id++;
        for(auto& w:{p.first,p.second})for(int k=0;k<3;++k)for(auto h:w)cout<<' '<<h[k];
        cout<<'\n';
    }
}
