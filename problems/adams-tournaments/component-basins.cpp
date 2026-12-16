// Run beside the original two prime basin certificates. All coordinates
// are doubled. Cuts use eighths to include ties and all open intervals.
#ifdef NDEBUG
#error Enable assertions for this certificate
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Int=int64_t;
using Key=array<int,9>;
using Edge=pair<int,int>;
int pop(int x){return __builtin_popcount(x);}
int rot(int x,int k){return x/3*3+(x+k)%3;}
struct Graph {
    int n,W=0;
    vector<int> rows,blocks;
    Int base;
    map<Edge,Int> change;
    Graph(int size,vector<int> parts):n(size),rows(n),blocks(parts){
        ifstream in(n==18?"score-basin-W.txt":"score-basin-harden-check.txt");
        string word;
        if(n==18)in>>word>>base;
        in>>word;assert(word=="rows");
        for(auto& r:rows)in>>r;
        if(n==27)in>>word>>word>>base;
        assert(in);
        ifstream data("score-basin-harden-all.txt");
        istream& lines=n==18?in:data;
        int i,j;Int a,b,d;
        while(lines>>i>>j>>a){
            if(n==18){lines>>d;assert(a==base+d);}
            else{lines>>b>>d;assert(d==a-1-b);}
            for(int k=0;k<3;k++){
                int x=rot(i,k),y=rot(j,k);
                assert(rows[x]>>y&1);
                assert(change.emplace(Edge{x,y},d).second);
            }
        }
        assert(change.size()==size_t(n*(n-1)/2));
        for(i=0;i<n;i++)for(j=0;j<n;j++){
            assert((rows[i]>>j&1)+(rows[j]>>i&1)==(i!=j));
            assert((rows[i]>>j&1)==(rows[rot(i,1)]>>rot(j,1)&1));
        }
        int start=3;
        for(int m:blocks){
            int mask=((1<<m)-1)<<start;
            for(int v=start;v<start+m;v++){
                assert((rows[v]>>(start+m))==(1<<(n-start-m))-1);
                int reach=1<<v;
                for(int a=0;a<m;a++)for(int y=start;y<start+m;y++)
                    if(reach>>y&1)reach|=rows[y]&mask;
                assert(reach==mask);
            }
            start+=m;
        }
        assert(start==n);
    }
    map<Key,Int> profiles(){
        map<Key,Int> dp={{Key{},1}};
        int start=3,l=3;
        for(int m:blocks){
            map<Key,Int> nx;
            for(auto& [p,f]:dp)for(int s=1;s<(1<<m);s++){
                Key v=p;
                for(int i=0;i<3;i++)v[i]+=pop(s&~(rows[i]>>start));
                v[l]=pop(s);nx[v]+=f;
            }
            start+=m;l++;dp.swap(nx);
        }
        return dp;
    }
    void scan(){
        auto dp=profiles();
        Int sets=0,triples=0,raised=0,nowin=0,wrong=0,flat=0,allbad=0;
        Int high=-INT64_MAX,low=INT64_MAX,maxGain=-INT64_MAX;
        Key maxKey{};Edge maxArc{};int cut=0;
        for(auto& [p,freq]:dp){
            sets+=freq;
            vector<int> q;
            for(int i=0;i<3;i++)q.push_back(p[i]*2);
            int pos=3;W=0;
            for(auto m:blocks){
                q.insert(q.end(),m,2*W+p[pos]);W+=p[pos++];
            }
            auto [lo,hi]=minmax_element(q.begin(),q.end());
            bool full=W==n-3;
            // Only backward arcs touching pivots can compete.
            vector<Edge> back;
            for(auto& kv:change){
                auto [i,j]=kv.first;
                if(q[i]>q[j])back.push_back(kv.first);
            }
            set<Edge> possible;
            map<Edge,int> choices;
            for(int t=4*(*lo)+1;t<4*(*hi);t++){
                if(t%4==0&&find(q.begin(),q.end(),t/4)!=q.end())continue;
                int best=0;vector<Edge> at;
                for(auto e:back){
                    auto [i,j]=e;
                    int score=16*(q[i]-q[j])-max(abs(4*q[i]-t),abs(4*q[j]-t));
                    if(score>best){at.clear();best=score;}
                    if(score==best)at.push_back(e);
                }
                assert(best>0&&!at.empty());
                bool win=false;
                for(auto e:at){
                    possible.insert(e);choices[e]=t;
                    if(change.at(e)<0)win=true;
                }
                if(!win)allbad+=freq;
            }
            for(auto e:possible){
                auto [y,z]=e;
                int d=q[y]-q[z];
                assert(0<d&&d<=2*(n-3));
                // Count each attainable (marking, maximizing arc) pair once.
                triples+=freq;
                raised+=freq*(change.at(e)>0);
                flat+=freq*(change.at(e)==0);
                Int sum=0;int winners=0,total=0;
                for(auto r:back){
                    auto [i,j]=r;
                    if((q[j]<=q[z]&&3*q[i]>=3*q[z]+d)||
                       (q[i]>=q[y]&&3*q[j]<=3*q[y]-d)){
                        total++;winners+=change.at(r)<0;sum+=change.at(r);
                    }
                }
                nowin+=freq*(winners==0);
                wrong+=freq*(sum>=0);
                high=max(sum,high);low=min(sum,low);
                if(change.at(e)>maxGain){
                    maxGain=change.at(e);maxKey=p;maxArc=e;cut=choices[e];
                }
                if(full)cout<<"all marks "<<y<<" "<<z<<" after "<<base+change.at(e)
                            <<" F0 decreases "<<winners<<" of "<<total<<" sum "<<sum<<"\n";
            }
        }
        cout<<"n "<<n<<" cycles "<<base<<" markings "<<sets<<" profiles "<<dp.size()<<"\n"
            <<"marking-arc pairs "<<triples<<" increasing "<<raised<<" tied "<<flat
            <<" bad grid cuts "<<allbad<<"\n"
            <<"F0 no decrease "<<nowin<<" nonnegative sum "<<wrong
            <<" sum range "<<low<<" "<<high<<"\n"
            <<"largest selected change "<<maxGain<<" arc "<<maxArc.first<<" "<<maxArc.second
            <<" t "<<cut<<"/8 profile";
        for(int i=0;i<3+int(blocks.size());i++)cout<<" "<<maxKey[i];
        cout<<endl;
    }
};
int main(){
    Graph(18,{3,3,3,3,3}).scan();
    Graph(27,{6,3,3,3,3,6}).scan();
}
