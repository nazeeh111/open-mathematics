// Finder for the contact graphs in the signed order-18 test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using List=vector<int>;
int bit(int i){return 1<<i;}
int low(int x){return __builtin_ctz(x);}
int sizeOf(unsigned x){return __builtin_popcount(x);}
void test(bool b){if(!b)throw runtime_error("contact search");}

struct Union {
    int a[12];
    Union(){iota(a,a+12,0);}
    bool link(int x,int y){
        int r=a[x],s=a[y];
        if(r==s)return false;
        for(int& z:a)if(z==r)z=s;
        return true;
    }
};

using Block=array<uint64_t,32>;
// Even charge vectors on n parts are indexed by their first n-1 bits.
Block parity[2048];
void setup() {
    for(int i=0;i<2048;i++)for(int j=0;j<2048;j++)
        if(!__builtin_parity(i&j))parity[i][j>>6]|=uint64_t(1)<<(j&63);
}

struct Trial {
    int t,s,n,m;
    List degree,order;
    int adj[12][12]{},u[18],v[18];
    map<string,List> table;
    int failed=0;
    Trial(int k,int p,List extra):t(k),s(p),n(k+int(extra.size())),m(18-p){
        degree.assign(t,3);
        degree.insert(degree.end(),extra.begin(),extra.end());
        for(int f=1;f<bit(m);f++)if(sizeOf(f)==m-n+1)order.push_back(f);
        uint32_t state=998867u;
        for(int i=int(order.size());i>1;i--){
            state=1664525u*state+1013904223u;
            swap(order[i-1],order[state%i]);
        }
    }
    // For c=11,12 keep a bit per charge vector. Each new forest
    // contributes an intersection of c-|F|-1 parity hyperplanes.
    bool pure(List& answer){
        int count=bit(n-7);
        Block uncovered;uncovered.fill(~uint64_t(0));
        for(int z:order){
            Union f,h;
            bool valid=true;
            for(int e=0;e<m;e++)if(!(z&bit(e)?f:h).link(u[e],v[e])){
                valid=false;break;
            }
            if(!valid)continue;
            int parts[12]{};
            for(int i=0;i<n-1;i++)parts[f.a[i]]|=bit(i);
            Block good;good.fill(~uint64_t(0));
            for(int a=0;a<n;a++)if(a!=f.a[n-1] && parts[a])
                for(int j=0;j<count;j++)good[j]&=parity[parts[a]][j];
            uint64_t changed=0,left=0;
            for(int j=0;j<count;j++){
                changed|=uncovered[j]&good[j];
                uncovered[j]&=~good[j];
                left|=uncovered[j];
            }
            if(changed)answer.push_back(z);
            if(!left)return true;
        }
        cerr<<"Unsupported charges";
        for(int i=0;i<bit(n-1);i++)if(uncovered[i>>6]>>(i&63)&1)cerr<<' '<<i;
        cerr<<'\n';return false;
    }
    bool mixed(List& answer){
        int lim=bit(n-1),positions[18]{},p=0;
        vector<unsigned> got(lim);
        for(int i=0;i<m;i++)if(u[i]==t||v[i]==t)positions[i]=bit(p++);
        test(p==degree[t] && p<=5);
        for(int z:order){
            Union f,h;
            bool valid=true;
            for(int e=0;e<m;e++)if(!(z&bit(e)?f:h).link(u[e],v[e])){
                valid=false;break;
            }
            if(!valid)continue;
            bool fresh=false;
            for(int a=z;;a=(a-1)&z){
                int mask=0,b=0;
                for(int y=a;y;y&=y-1){
                    int e=low(y);
                    mask^=bit(u[e])|bit(v[e]);
                    b^=positions[e];
                }
                auto& w=got[mask&(lim-1)];
                if(!(w&(1u<<b))){w|=1u<<b;fresh=true;}
                if(!a)break;
            }
            if(fresh)answer.push_back(z);
        }
        return find(got.begin(),got.end(),0u)==got.end();
    }
    bool cuts(int len){
        int boundary[4096]{},twice[4096]{};
        int link[12]{},dups[12]{};
        for(int a=0;a<len;a++)for(int b=0;b<len;b++){
            if(adj[a][b]>=1)link[a]|=bit(b);
            if(adj[a][b]>=2)dups[a]|=bit(b);
            // Three links force a smaller cut, or equivalently may
            // be tested directly below without restricting multiplicity.
        }
        for(int mask=1;mask<bit(len);mask++){
            int i=low(mask),q=mask&(mask-1);
            int inc=sizeOf(link[i]&q)+sizeOf(dups[i]&q);
            for(int a=dups[i]&q;a;a&=a-1)inc+=adj[i][low(a)]-2;
            int k=boundary[mask]=boundary[q]+degree[i]-2*inc;
            twice[mask]=twice[q]+degree[i];
            if(k>3)continue;
            int inside=(twice[mask]-k)/2+(mask&bit(t)?s:0),rest=18-k-inside;
            if(inside && rest && (k<3 || (inside>=3 && rest>=3)))return false;
        }
        return true;
    }
    void record(){
        if(t==8&&!s){
            // Sort the three square rows on the triangle columns.
            for(int j=t+1;j<n;j++)
                if(lexicographical_compare(adj[j],adj[j]+t,adj[j-1],adj[j-1]+t))return;
        }
        if(!cuts(n))return;
        string key;int r=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            key+=char('0'+adj[i][j]);
            for(int k=0;k<adj[i][j];k++){test(r<m);u[r]=i;v[r++]=j;}
        }
        test(r==m && !table.count(key));
        auto& word=table[key];
        bool ok=s?mixed(word):pure(word);
        if(!ok){
            cerr<<"Missing "<<t<<" "<<s<<" "<<key<<'\n';
            failed++;word.clear();
        }
    }
    void finish(int i,int first,List& rem){
        if(i==n){record();return;}
        if(!rem[i]){finish(i+1,max(t,i+2),rem);return;}
        for(int j=first;j<n;j++)if(rem[j]){
            ++adj[i][j];++adj[j][i];--rem[i];--rem[j];
            finish(i,j,rem);
            --adj[i][j];--adj[j][i];++rem[i];++rem[j];
        }
    }
    void add(const List& code){
        List rem=degree;
        for(int j=1;j<t;j++)for(int i=0;i<j;i++){
            int z=(code[j]>>i)&1;
            adj[i][j]=adj[j][i]=z;
            rem[i]-=z;rem[j]-=z;
        }
        if(cuts(t))finish(0,t,rem);
    }
    void save()const{
        size_t total=0;
        for(const auto& [key,list]:table){
            cout<<t<<' '<<s<<' '<<key;
            for(int f:list)cout<<' '<<f;
            cout<<'\n';total+=list.size();
        }
        cout.flush();test(bool(cout));
        cerr<<t<<" "<<s<<" graphs "<<table.size()<<" forests "<<total<<" missing "<<failed<<endl;
    }
};

int main(int argc,char**argv)try{
    test(argc==1||argc==3);
    setup();
    vector<List> rows;
    char a;int n,e;
    while(cin>>a>>n>>e){
        test(a=='R' && 4<=n && n<=12);
        List g(n);for(int& i:g)test(bool(cin>>i));
        rows.push_back(g);
    }
    test(cin.eof());
    for(auto [t,s,x]:vector<tuple<int,int,List>>{
        {4,10,{4}},{6,5,{4,4}},{6,7,{4}},{7,5,{5}},{8,4,{4}},
        {8,0,{4,4,4}},{9,0,{4,5}},{10,0,{6}},{12,0,{}}}){
        if(argc==3 && (t!=stoi(argv[1])||s!=stoi(argv[2])))continue;
        Trial trial(t,s,x);
        for(auto& g:rows)if(t==int(g.size()))trial.add(g);
        trial.save();test(!trial.failed && !trial.table.empty());
    }
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
