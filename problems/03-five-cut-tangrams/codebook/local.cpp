// Enumerate all parity-even factors and try tiling them by <=5 identical block pairs.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Table=vector<vector<int>>;
struct Interval{int a,b;};

bool cover(const vector<Interval>& todo,int size,int pairs,int longest,const Table& lcp) {
    if(size==0) return true;
    if(!pairs || (int)todo.size()>2*pairs || size>2*pairs*longest) return false;
    auto first=todo.front();
    int minlen=max(1,size/2-(pairs-1)*longest);
    for(auto gap:todo) for(int q=max(first.a+minlen,gap.a);q+minlen<=gap.b;++q) {
        int cap=min({first.b-first.a,q-first.a,gap.b-q,lcp[first.a][q]});
        for(int n=minlen;n<=cap;++n){
            vector<Interval> after;
            for(auto g:todo) {
                if(g.a==first.a) g.a+=n;
                if(g.a<=q && q<g.b) {
                    if(g.a<q) after.push_back({g.a,q});
                    g.a=q+n;
                }
                if(g.a<g.b) after.push_back(g);
            }
            if(cover(after,size-2*n,pairs-1,longest,lcp)) return true;
        }
    }
    return false;
}
bool check(const string& w,int cutoff){
    int n=w.size();
    Table lcp(n+1,vector<int>(n+1)), longest=lcp;
    vector<int> parity(n+1);
    for(int j=n-1;j>=0;--j) for(int k=j+1;k<n;++k){
        if(w[j]!=w[k]) continue;
        lcp[j][k]=1+lcp[j+1][k+1];
        for(int r=1;r<=min(lcp[j][k],k-j);++r)
            longest[j][k+r]=max(longest[j][k+r],r);
    }
    for(int j=0;j<n;++j) parity[j+1]=parity[j]^(1<<(w[j]-'0'));
    for(int len=2;len<=min(n,cutoff);++len) for(int a=0;a+len<=n;++a){
        int b=a+len;
        int r=longest[a][b]=max({longest[a][b],longest[a+1][b],longest[a][b-1]});
        if(parity[a]==parity[b] && len<=10*r && cover({{a,b}},len,5,r,lcp)){
            cerr<<"paired factor at "<<a<<" length "<<len<<" "<<w.substr(a,len)<<endl;
            return false;
        }
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream in(argv[1]);vector<string> words;string w;
    while(in>>w) words.push_back(w);
    int cutoff=stoi(argv[2]), checked=0;
    for(int i=0;i<(int)words.size();++i) for(int j=0;j<(int)words.size();++j) if(i!=j){
        if(!check(words[i]+words[j],cutoff)){cerr<<"blocks "<<i<<" "<<j<<endl;return 1;}
        ++checked;
    }
    cout<<checked<<" ordered distinct block pairs passed through length "<<cutoff<<endl;
}
