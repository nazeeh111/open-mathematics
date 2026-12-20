// Verify both complete lists of sign masks for one interval.
#include <algorithm>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
static vector<U> readlist(const char* name,int f,int b,int k) {
    ifstream in(name);
    if(!in)abort();
    vector<U> out;
    string line;
    while(getline(in,line)){
        U x=0;
        const char* end=line.data()+line.size();
        auto p=from_chars(line.data(),end,x);
        if(p.ec!=errc()||p.ptr!=end||line.empty()||(x>>(f-5))!=U(b)||
           __builtin_popcountll(x)!=k)abort();
        out.push_back(x);
    }
    if(!in.eof())abort();
    sort(out.begin(),out.end());
    if(adjacent_find(out.begin(),out.end())!=out.end())abort();
    return out;
}
int main(int argc,char**argv){
    if(argc!=5)abort();
    const int k[]={18,17,17,18,18,16};
    int h=atoi(argv[1]),j=atoi(argv[2]);
    if(h<0||h>=6||j<0||j>=32)abort();
    int f=h<2?35:34;
    auto x=readlist(argv[3],f,j^(j>>1),k[h]);
    if(x!=readlist(argv[4],f,j^(j>>1),k[h]))abort();
    U s=0,t=0;
    for(U u:x){s+=u;t+=u*u;}
    cout<<h<<" "<<j<<" "<<x.size()<<" "<<s<<" "<<t;
    if(x.size())cout<<" "<<x[0]<<" "<<x[x.size()/2]<<" "<<x.back();
    cout<<"\n";
}
