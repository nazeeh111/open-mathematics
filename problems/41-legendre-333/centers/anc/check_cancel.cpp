// Second enumeration of zero sums of exceptional types.
// Store the smaller sorted half. Do not reduce the initial subsums by symmetry.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using R=array<int,9>;
using T=array<int,18>;
using V=vector<int>;
using Q=array<int,4>;
int field(int a){int t=a%37;return t<0?t+37:t;}
int iv[37];
int small(int t){return min(t%37,37-t%37)-1;}
int n;
struct Word {U w;int a,b;};
struct Node{
   int weight,y,z;
   T defect;
   vector<Word> group;
   int mapto[18];
   U key;
};
Node node[72];
void rows(const char* path){
    for(int a=1;a<=36;++a)for(int b=1;b<=36;++b)if(a*b%37==1)iv[a]=b;
    map<T,int> idx;
    ifstream f(path);
    string tag;
    int count=0;
    while(f>>tag){
       if(tag!="partial"){string v;getline(f,v);continue;}
       U w;f>>w;assert(f);
       string v;getline(f,v);
       auto test=[w](int r){return __builtin_popcountll(w&((w>>r)|(w<<(37-r))));};
       T d{};
       for(int k=1;k<=18;++k){
           int a=test(10*k%37)-test(k);
           assert(abs(a)<=4&&a%4==0);
           d[k-1]=a/4;
       }
       R p{};
       for(U q=w;q;q&=q-1){
          int j=__builtin_ctzll(q),y=-2;
          for(int& x:p){x+=y;y=field(y*j);}
       }
       int h=p[0]+37;
       assert((h==1||h==9)&&p[1]%37==0&&d!=T{});
       int y=field(p[2]*iv[2]),z=field(p[4]*iv[24]);
       auto r=idx.find(d);
       if(r==idx.end()){
           assert(n<72);
           node[n].defect=d;node[n].weight=h;
           node[n].y=y;node[n].z=z;
           idx.emplace(d,n++);
       }
       auto& a=node[idx.at(d)];
       assert(a.weight==h&&a.y==y&&a.z==z);
       a.group.push_back({w,field(p[3]*iv[6]),field(p[5]*iv[120%37])});
       ++count;
    }
    assert(count==180&&n==72);
    for(int j=0;j<n;++j){
       auto& u=node[j];
       for(int z:u.defect)u.key=u.key*9+z;
       set<int> orbit;
       for(int i=0,h=1;i<18;++i,h=h*2%37){
          T v{};
          for(int s=0;s<18;++s)v[s]=u.defect[small((s+1)*h)];
          u.mapto[i]=idx.at(v);orbit.insert(idx.at(v));
       }
       assert(orbit.size()==18);
       assert(u.group.size()==2||u.group.size()==4);
    }
}
struct Link{U key;int code,next;};
struct Enumeration{
    int l,r;
    vector<Link> arr;
    vector<int> head;
    V v;
    set<V> found;
    static int slot(U t){return int((t*UINT64_C(11400714819323198485))>>43);}
    void save(int i,int start,int a,U k){
        if(i==l){
           int j=slot(k);
           arr.push_back({k,a,head[j]});
           head[j]=int(arr.size())-1;
           return;
        }
        for(int b=start;b<n;++b)save(i+1,b,a*72+b,k+node[b].key);
    }
    static V rotate(const V& v,int h){
       V w;
       for(int i:v)w.push_back(node[i].mapto[h]);
       sort(w.begin(),w.end());return w;
    }
    void meet(int i,int start,U key){
       if(i==l+r){
          for(int h=head[slot(key)];h>=0;h=arr[h].next){
             if(arr[h].key!=key)continue;
             int u=arr[h].code;
             if(l&&u%72>v[l])continue;
             for(int j=l-1;j>=0;--j){v[j]=u%72;u/=72;}
             T s{};
             for(int t:v)for(int j=0;j<18;++j)s[j]+=node[t].defect[j];
             if(s==T{})found.insert(v);
          }
          return;
       }
       for(int j=start;j<n;++j){v[i]=j;meet(i+1,j,key-node[j].key);}
    }
    void run(){
       for(int k=1;k<=9;++k){
          l=k/2;r=k-l;
          arr.clear();found.clear();head.assign(1<<21,-1);v.resize(k);
          arr.reserve(1215450);save(0,0,0,0);
          meet(l,0,0);
          if(k<=2)assert(found.empty());
          map<int,int> polys;int covered=0;
          for(const V& u:found){
             int b=0;
             for(int i:u)b+=node[i].weight==9;
             set<V> orbit;
             for(int h=0;h<18;++h)orbit.insert(rotate(u,h));
             if(*orbit.begin()!=u)continue;
             for(auto& t:orbit)assert(found.count(t));
             covered+=orbit.size();
             ++polys[b];
             cout<<"shape "<<k<<' '<<b<<' '<<18/orbit.size();
             for(int j:u)cout<<' '<<j;
             cout<<"\n";
          }
          assert(size_t(covered)==found.size());
          cout<<"order "<<k<<' '<<arr.size()<<' '<<covered;
          for(auto [b,c]:polys)cout<<' '<<b<<' '<<c;
          cout<<endl;
       }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    rows(argv[1]);Enumeration e;
    e.run();
    cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
