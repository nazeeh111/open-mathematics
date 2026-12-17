// Independently enumerate all transitions, with a bit in a vector for each
// class of edge weights.  No path, profiling or graph code from small-search.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void require(bool ok) { if(!ok) throw runtime_error("small side assertion"); }
using Tests=bitset<1024>;
using Edge=pair<int,int>;
using Path=vector<int>;
using Blocks=array<Path,21>;

struct Split {
    int parent[21];
    Split(){for(int i=0;i<21;i++)parent[i]=i;}
    int get(int e){return parent[e]==e?e:parent[e]=get(parent[e]);}
    void join(int a,int b){parent[get(a)]=get(b);}
};
struct Case {
    int s,states;
    vector<Edge> E;
    vector<int> at[12],basis;
    Tests mask,odd,wt[21],whole,T[8],B[3][2],cap[3][2];

    Case(int order,vector<Edge> edges):s(order-3),E(edges){
        Split tree;
        for(int e=int(E.size())-1;e>=0;e--){
            auto [u,v]=E[e];
            at[u].push_back(e); at[v].push_back(e);
            if(tree.get(u)!=tree.get(v))tree.join(u,v);
            else basis.push_back(e);
        }
        require(int(E.size())==2*s+3 && int(basis.size())==s+1);
        states=1<<(s+1);
        for(int k=0;k<states;k++){
            mask[k]=1;
            for(int j=0;j<=s;j++)wt[basis[j]][k]=(k>>j)&1;
        }
        for(int e:basis)odd^=wt[e];
        for(int v=0;v<s+3;v++)require(at[v].size()==(v<s?4u:2u));
    }

    // Partition by edge equivalence, test degrees and record either three
    // direct paths, or two with a balanced cycle using the unused terminal.
    void inspect(Split d,bool closed){
        Blocks blocks;
        for(int e=0;e<int(E.size());e++)blocks[d.get(e)].push_back(e);
        Tests good=mask,P[3];
        int seen[3]={},inside[3]={},count=0;
        Tests pairValue;
        for(auto const& a:blocks)if(a.size()){
            int inc[12]={};
            Tests p;
            for(int e:a){inc[E[e].first]++;inc[E[e].second]++;p^=wt[e];}
            int ends=0,U=0;
            for(int x=0;x<s+3;x++){
                if(!inc[x])continue;
                if(inc[x]>2)return;
                if(inc[x]==1){require(x>=s && !closed);ends|=1<<(x-s);}
                if(x<s)U|=1<<x;
            }
            if(!ends){good&=~p;continue;}
            int i=(7^ends)-1;
            if(i==3)i=2; // masks 1,2,4 are indexed 0,1,2.
            require(0<=i && i<3);
            if(!count)pairValue=p;
            seen[i]++;P[i]=p;inside[i]=U;count++;
        }
        if(closed){whole|=good;return;}
        if(count==3){
            for(int i=0;i<3;i++){
                require(seen[i]==1);
                if(!(inside[(i+1)%3]&inside[(i+2)%3])){
                    B[i][0]|=good&~P[i]; B[i][1]|=good&P[i];
                }
            }
            for(int w=0;w<8;w++){
                Tests active=good;
                for(int i=0;i<3;i++)active&=(w>>i&1)?P[i]:~P[i];
                T[w]|=active;
            }
        }
        if(count==2){
            for(int i=0;i<3;i++)if(seen[i]==2)
                for(int p=0;p<2;p++){
                    Tests a=good&(p?(P[i]|pairValue):~(P[i]&pairValue));
                    cap[i][p]|=a;B[i][p]|=a;
                }
        }
    }
    void recurse(Split d,int v){
        if(v==s){
            inspect(d,false);
            for(int i=s;i<s+3;i++)d.join(at[i][0],at[i][1]);
            inspect(d,true);
            return;
        }
        for(int i=1;i<=3;i++){
            Split b=d;
            b.join(at[v][0],at[v][i]);
            b.join(at[v][i%3+1],at[v][(i+1)%3+1]);
            recurse(b,v+1);
        }
    }
    int check(){
        recurse(Split(),0);
        Tests ok,universal=mask&~odd;
        for(int w=0;w<8;w++){
            Tests valid=T[w]&(whole|odd);
            for(int i=0;i<3;i++)valid&=B[i][(w>>i)&1];
            ok|=valid;
            if(!(__builtin_popcount(w)&1))universal&=T[w];
        }
        for(int i=0;i<3;i++)universal&=cap[i][0]&cap[i][1];
        require(ok==mask || (s==5 && (ok|universal)==mask));
        if(s==5 && ok!=mask){
            // Enumerate every switch on the eight vertices of each mixed
            // model. Test the unique representative zero on the tree.
            for(int j=s;j<s+3;j++)for(int e:at[j]){
                int found=0;
                for(int sw=0;sw<1<<(s+3);sw++){
                    int k=0;bool normal=true;
                    for(int z=0;z<int(E.size());z++){
                        auto [x,y]=E[z];
                        if(((sw>>x)^(sw>>y)^((x<s && y<s)||z==e))&1){
                            auto it=find(basis.begin(),basis.end(),z);
                            if(it==basis.end()){normal=false;break;}
                            k|=1<<int(it-basis.begin());
                        }
                    }
                    if(normal){require(ok[k]);++found;}
                }
                require(found==2);
            }
        }
        return int((mask&~ok).count());
    }
};

int main() try {
    string str;int num[13]={},roots[13]={},sign[13]={},extra[13]={};
    while(getline(cin,str)){
        require(str.size()>1);
        int n=str[0]-63;
        require(n>=6 && (n<=10 || n==12) && int(str.size())==1+(n*(n-1)/2+5)/6);
        int adj[12]={},pos=0;
        vector<Edge>es;
        for(int v=0;v<n;v++)for(int u=0;u<v;u++,pos++)
            if(((str[1+pos/6]-63)>>(5-pos%6))&1){
                adj[u]|=1<<v;adj[v]|=1<<u;es.emplace_back(u,v);
            }
        for(int v=0;v<n;v++)require(__builtin_popcount(adj[v])==4);
        ++num[n];
        bool atom=true;
        for(int M=1;M<(1<<(n-1));M++){
            int k=__builtin_popcount(M);
            if(k==1 || k==n-1)continue;
            int cut=0;
            for(int v=0;v<n;v++)if((M>>v)&1)cut+=__builtin_popcount(adj[v]&~M);
            if(cut<6)atom=false;
        }
        if(!atom)continue;
        for(auto [u,v]:es)for(int w=v+1;w<n;w++)if((adj[u]&adj[v]&(1<<w))){
            int ids[12],cnt=0,t=n;
            for(int x=n-1;x>=0;x--)ids[x]=(x==u||x==v||x==w)?--t:cnt++;
            vector<Edge>side;
            for(auto [a,b]:es)if(ids[a]<n-3 || ids[b]<n-3)side.emplace_back(ids[a],ids[b]);
            if(n==12){
                // Require a triangle-free side and a simple projection.
                int I=((1<<n)-1)^((1<<u)|(1<<v)|(1<<w));
                bool bad=false;
                for(auto [a,b]:es)if((adj[a]&adj[b]&I)&&(I>>a&1)&&(I>>b&1))bad=true;
                for(int a:{u,v,w})for(int b:{u,v,w})
                    if(a<b && (adj[a]&I)==(adj[b]&I))bad=true;
                for(int x:{u,v,w}){
                    int y=__builtin_ctz(adj[x]&I);
                    if(adj[y]&I&adj[x])bad=true;
                }
                if(bad)continue;
            }
            Case p(n,side);
            ++roots[n];sign[n]+=p.states;extra[n]+=p.check();
        }
    }
    require(cin.eof() && num[6]==1 && num[7]==2 && num[8]==6 && num[9]==16 && num[10]==60 && num[12]==1547);
    for(int n:{6,7,8,9,10,12})cout<<n<<" "<<roots[n]<<" "<<sign[n]<<" "<<extra[n]<<"\n";
} catch(exception const& e){cerr<<e.what()<<"\n";return 1;}
