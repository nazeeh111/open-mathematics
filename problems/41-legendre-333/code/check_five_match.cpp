// Independent direct-correlation join at powers of two modulo 37.
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
static U fingerprint(int type,U m) {
    short a[74];
    const int T[][3]={{-1,0,-1},{5,0,-1},{1,1,-1},{-5,1,-1},{1,-5,-1},{1,1,5}};
    int t=0;
    for(int j=0;j<37;j++) {
        int s=j<3?T[type][j]:0;
        if(!s){s=(m&1)?3:-3;m>>=1;}
        t+=s;
        a[j]=a[37+j]=short(s);
    }
    assert(!m&&t==1);
    U b=7;
    for(int j=0,d=1;j<18;j++,d=d*2%37) {
        int c=0;
        for(int k=0;k<37;k++)c+=int(a[k])*a[k+d];
        if(type>1)c=-18-c;
        b^=U(c+1024);
        b*=1099511628211ULL;
    }
    return b;
}
static void read_list(int h,vector<U>& a,int cap){
    a.reserve(cap);
    U s=0;
    for(int j=0;j<32;j++){
        string file;
        if(!getline(cin,file))abort();
        ifstream in(file);
        if(!in)abort();
        U x;
        while(in>>x){
            U v=fingerprint(h,x);
            a.push_back(v);s+=v;
        }
        if(!in.eof())abort();
    }
    sort(a.begin(),a.end());
    cout<<"scan "<<h<<" "<<a.size()<<" "<<s<<"\n";
    a.erase(unique(a.begin(),a.end()),a.end());
}
int main(int argc,char** argv) {
    assert(argc==2);
    int type=atoi(argv[1]);assert(type==0||type==1);
    vector<U> a;
    read_list(type,a,type?20000000:60000000);
    cout<<"keys "<<a.size()<<"\n";
    long long hits=0;
    for(int h=type?2:3;h<=(type?2:5);h++){
        vector<U>b;
        read_list(h,b,h==2?55000000:18000000);
        auto x=a.begin(),y=b.begin();
        while(x!=a.end()&&y!=b.end()){
            if(*x<*y)++x;
            else if(*x>*y)++y;
            else{cout<<"match "<<h<<" "<<*x<<"\n";hits++;++x;++y;}
        }
    }
    cout<<"matches "<<hits<<"\n";
}
