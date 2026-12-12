// Generate nine transition words for each admissible assignment of
// the two distinguished vertices. Use distinct edge indices throughout.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Mask=uint32_t;
using Edge=pair<int,int>;
Mask one(int i){return Mask(1)<<i;}
int first(Mask x){return __builtin_ctz(x);}
int sizeOf(Mask x){return __builtin_popcount(x);}
void require(bool ok,const char* message){if(!ok)throw runtime_error(message);}
uint64_t accepted[14]{};

struct Witnesses {
    int n,m,other[26],tail[26],head[26];
    Mask incident[13]{},cycles[13]{};
    int answer[9]{},needed=9;
    int pairing(int v,Mask used)const {
        Mask next=incident[v],e=next&-next;next^=e;
        for(int j=0;j<3;j++) {
            Mask f=next&-next;
            if(sizeOf(used&(e|f))!=1)return j;
            next^=f;
        }
        throw runtime_error("incomplete pairing");
    }
    bool record(int k) {
        bool joined=false;
        int length[2]{};
        for(int j=0;j<k;j++) {
            bool a=(incident[0]&cycles[j])!=0,b=(incident[1]&cycles[j])!=0;
            if(a&&b)joined=true;
            if(a)length[0]+=sizeOf(cycles[j]);
            if(b)length[1]+=sizeOf(cycles[j]);
        }
        if(!joined && (!(length[0]&1)||!(length[1]&1)))return false;
        int turns[13],code=0;
        for(int i=n-1;i>=0;i--) {
            int j=0;
            while(j<k && !(cycles[j]&incident[i]))++j;
            require(j<k,"missing vertex");
            turns[i]=pairing(i,cycles[j]);
            code=3*code+turns[i];
        }
        // The value zero is reserved for a missing witness.
        for(int i=0;i<9;i++) {
            if(!answer[i] && i%3!=turns[0] && i/3!=turns[1]) {
                answer[i]=code+1;--needed;
            }
        }
        return !needed;
    }
    bool search(Mask avail,int k) {
        if(!avail)return record(k);
        int e=first(avail);
        return path(avail,k,tail[e],head[e],one(e),one(tail[e]));
    }
    bool path(Mask avail,int k,int start,int v,Mask pathMask,Mask visits) {
        if(v==start) {
            if((sizeOf(pathMask)&1) && !(visits&3))return false;
            cycles[k]=pathMask;
            return search(avail^pathMask,k+1);
        }
        if(visits&one(v))return false;
        for(Mask z=avail&incident[v]&~pathMask;z;z&=z-1) {
            int e=first(z);
            if(path(avail,k,start,v^other[e],pathMask|one(e),visits|one(v)))return true;
        }
        return false;
    }
    void check(const vector<Edge>& edges) {
        m=int(edges.size());n=m/2;
        require(m==2*n && 2<=n && n<=13,"order");
        for(int e=0;e<m;e++) {
            auto [a,b]=edges[e];other[e]=a^b;tail[e]=a;head[e]=b;
            incident[a]|=one(e);incident[b]|=one(e);
        }
        for(int i=0;i<n;i++)require(sizeOf(incident[i])==4,"degree");
        for(Mask z=1;z<one(n-1);++z) {
            Mask cut=0;
            for(Mask q=z;q;q&=q-1)cut^=incident[first(q)];
            if(sizeOf(cut)<4)return;
        }
        require(search(one(m)-1,0),"uncovered assignment");
        ++accepted[n];
        cout<<n;
        for(auto [a,b]:edges)cout<<' '<<a<<' '<<b;
        for(int a:answer)cout<<' '<<a-1;
        cout<<'\n';
    }
};
void assign(vector<Edge>& e,const vector<int>& deficit,int i,int x,int y) {
    if(i==int(deficit.size())) {
        if(!x && !y)Witnesses().check(e);
        return;
    }
    size_t k=e.size();
    for(int a=0;a<=deficit[i];++a)if(a<=x && deficit[i]-a<=y) {
        for(int j=0;j<deficit[i];j++)e.emplace_back(j<a?0:1,i+2);
        assign(e,deficit,i+1,x-a,y-deficit[i]+a);
        e.resize(k);
    }
}
int main() try {
    string word;
    while(getline(cin,word)) {
        int s=word.at(0)-63;
        require(0<=s && s<=11,"ordinary order");
        vector<int> deficit(s,4);
        int k=0;vector<Edge> e;
        for(int j=0;j<s;j++)for(int i=0;i<j;i++,k++) {
            if((word.at(1+k/6)-63)&(32>>(k%6))) {
                e.emplace_back(i+2,j+2);--deficit[i];--deficit[j];
            }
        }
        int links=int(e.size())-2*s+4;
        if(links<0 || links>4)continue;
        for(int z=0;z<links;z++)e.emplace_back(0,1);
        bool pass=true;
        for(Mask a=1;a<one(s);a++)if(sizeOf(a)>=3) {
            int m=0;
            for(auto [i,j]:e)if(i>=2 && (a&one(i-2)) && (a&one(j-2)))m++;
            if(m>2*sizeOf(a)-4){pass=false;break;}
        }
        if(pass)assign(e,deficit,0,4-links,4-links);
    }
    cout.flush();require(cin.eof()&&cout,"I/O error");
    for(int n=2;n<=13;n++)cerr<<"ordinary "<<n-2<<" accepted "<<accepted[n]<<endl;
    return 0;
} catch(const exception& e){cerr<<"junction-search: "<<e.what()<<endl;return 1;}
