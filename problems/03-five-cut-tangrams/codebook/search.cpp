#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct Gap {int lo, hi;};
using Gaps = vector<Gap>;

// Are the uncovered intervals tiled by at most k pairs of identical blocks?
bool tiled(const string& w, const Gaps& gaps, int size, int k) {
    if (!size) return true;
    if (!k || (int)gaps.size()>2*k) return false;
    int need=(size+2*k-1)/(2*k);
    for (auto g:gaps) for (int p=g.lo;p+need<=g.hi;++p) {
        for (auto h:gaps) for (int q=max(h.lo,p+need); q+need<=h.hi;++q) {
            int cap=min({q-p,g.hi-p,h.hi-q,size/2});
            if(w.compare(p,need,w,q,need)) continue;
            for(int n=need;n<=cap;++n) {
                if(w[p+n-1]!=w[q+n-1]) break;
                Gaps rest;
                for(auto a:gaps) {
                    int l=a.lo;
                    for(int t:{p,q}) if(a.lo<=t && t<a.hi) {
                        if(l<t) rest.push_back({l,t});
                        l=t+n;
                    }
                    if(l<a.hi) rest.push_back({l,a.hi});
                }
                if(tiled(w,rest,size-2*n,k-1)) return true;
            }
        }
    }
    return false;
}
bool bad(const string& w,int end,int cutoff,int before) {
    int parity=0;
    for(int start=end-1;start>=max(0,end-cutoff);--start) {
        parity ^= 1<<(w[start]-'0');
        if(!parity && start<before && tiled(w,{{start,end}},end-start,5)) return true;
    }
    return false;
}
bool seam(const string& a,const string& b,int cutoff) {
    string w=a+b;
    for(int end=a.size()+1;end<=min(w.size(),a.size()+cutoff);++end)
        if(bad(w,end,cutoff,a.size())) return false;
    return true;
}
int main(int argc,char** argv){
    if(argc<5) return 1;
    int N=stoi(argv[1]), cutoff=stoi(argv[2]), count=stoi(argv[3]);
    mt19937 rng(stoi(argv[4]));
    string prefix=argc>5?argv[5]:"01234021";
    vector<string> accepted;
    // Grow a return word to the designated prefix, restart after repeated dead ends.
    for(int round=0;(int)accepted.size()<count;++round) {
        string w=prefix;
        for(int attempts=0;attempts<20*N && (int)w.size()<N;++attempts){
            array<char,5> letters={'0','1','2','3','4'};
            shuffle(letters.begin(),letters.end(),rng);
            bool ok=false;
            for(char c:letters) {
                w+=c;
                if(!bad(w,w.size(),cutoff,w.size())) {ok=true;break;}
                w.pop_back();
            }
            if(!ok) w.resize(max((int)prefix.size(),(int)w.size()-4-(int)(rng()%6)));
        }
        if((int)w.size()!=N || !seam(w,prefix,cutoff)) continue;
        bool ok=true;
        for(auto& v:accepted) if(!seam(w,v,cutoff)||!seam(v,w,cutoff)){ok=false;break;}
        if(!ok) continue;
        accepted.push_back(w);
        cout<<w<<endl;
        cerr<<"accepted "<<accepted.size()<<" trial "<<round<<endl;
    }
}
