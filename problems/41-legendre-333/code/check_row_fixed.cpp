// Each row is indexed by a template, a reflection and a prescribed sign.
// Group assignments by multiplicities, compute exact margin correlations,
// then check ordinary sign correlations in increasing order.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using Word=array<int,9>;
using Template=array<short,37>;
using Pair=array<int,2>;
using Types=array<int,9>;
using Assignment=array<unsigned char,9>;
using Counts=array<int,14>;
using Array=array<Template,12>;
static constexpr int vals[6]={1,1,5,11,11,13};
static void require(bool a){if(!a)abort();}
struct Set{
    Counts key;
    vector<Assignment> v;
};
struct Catalogue{
    Word row;
    vector<Set> data;
    map<Counts,int> index;
    int quota0,quota4;
    void form(int r,Types& types,int c,int d){
        if(c>quota0||d>quota4)return;
        if(r<9){
            for(int t=0;t<(quota4?6:4);t++)if(vals[t]==abs(row[r])){
                types[r]=t;
                form(r+1,types,c+(t==0),d+(t==4));
            }
            return;
        }
        for(int orient=0;orient<512;orient++){
            Assignment labels{};
            Counts q{};q[12]=c;q[13]=d;
            for(int j=0;j<9;j++){
                int t=types[j],p=(row[j]>0?1:-1),y=(orient>>j)&1;
                q[t]+=p;q[t+6]+=(y?-p:p);
                labels[j]=2*t+y;
            }
            auto it=index.emplace(q,int(data.size()));
            if(it.second)data.push_back({q,{}});
            data[it.first->second].v.push_back(labels);
        }
    }
    void make(const Word& w,int level){
        if(data.size())return;
        row=w;
        quota0=5+level;quota4=level;
        Types t{};form(0,t,0,0);
    }
};
static Template convert(int mask,int sum){
    Template y{};
    y[0]=sum%3==1?1:-1;
    int h=1,acc=y[0];
    for(int r=0;r<36;r++){
        acc+=(y[h]=((mask>>(r%12))&1)?1:-1);
        h=2*h%37;
    }
    require(acc==sum);
    return y;
}
struct Forms{
    Array a,parts;
    void setup(const int* masks){
        for(int j=0;j<6;j++){
            auto u=masks[j]<0?Template{}:convert(masks[j],vals[j]);
            a[2*j]=u;
            for(int s=0;s<37;s++){
                int x=u[s],y=u[(37-s)%37];
                a[2*j+1][s]=y;
                parts[j][s]=(x+y)/2;
                parts[j+6][s]=(x-y)/2;
            }
        }
    }
};
static int cor(const Template& u,int d){
    int res=0;
    for(int j=0;j<37;j++)res+=u[j]*u[(j+d)%37];
    return res;
}
static U labels;
static U match_key(const Forms& ft,const Set& e,bool other,int m){
    int r0=other?5+m-e.key[12]:e.key[12];
    int r4=other?m-e.key[13]:e.key[13];
    Template w{};
    for(int i=0;i<12;i++)if(int v=e.key[i])
        for(int j=0;j<37;j++)w[j]+=v*ft.parts[i][j];
    // All correlations are 1 modulo 4. The missing sixth nonzero
    // correlation follows from the sum and symmetry under 10 and -1.
    int energy=cor(w,0);
    require(w[0]==1 && r0>=0 && r0<=6 && (r4==0||r4==1));
    if(energy>613)return 0;
    int s=other?650-energy:energy;
    require((s-1)%4==0);
    U key=U(16+2*r0+r4)*256+(s-1)/4;
    for(int j:{1,2,4,8,16}){
        int v=cor(w,j);
        if(other)v=-18-v;
        require((v-1)%4==0&&v>=-635&&v<=615);
        key=key*512+(v+639)/4;
    }
    return key;
}
struct Exact{
    bitset<333> p;
    short values[167]{};
    Exact(const Forms& ft,const Assignment& a,const Word& w){
        for(int i=0;i<333;i++)p[i]=(ft.a[a[i%9]][i%37]<0)^(w[i%9]<0);
        require(p.count()==166);
        fill(values,values+167,-1);
    }
    int at(int i){
        if(values[i]<0)values[i]=int((p&((p<<i)|(p>>(333-i)))).count());
        return values[i];
    }
};
static U net,candidates,raw,success,fail[167];
static void full(const Forms& ft,const Set& a,const Word& x,const Set& b,const Word& y){
    net++;
    candidates+=a.v.size()*b.v.size();
    raw+=a.v.size()+b.v.size();
    vector<Exact> X;X.reserve(a.v.size());
    for(auto& aa:a.v)X.emplace_back(ft,aa,x);
    for(auto& bb:b.v){
        Exact q(ft,bb,y);
        for(auto& p:X){
            int i=1;
            while(i<=166&&p.at(i)+q.at(i)==165)i++;
            if(i>166){
                success++;
                cout<<"solution\n";
                for(auto z:{p.p,q.p}){
                    for(int j=0;j<333;j++)cout<<(z[j]?'-':'+');
                    cout<<endl;
                }
                exit(9);
            }
            fail[i]++;
        }
    }
}
static void solve(const Forms& ft,const Catalogue& a,const Catalogue& b,int m){
    vector<pair<U,int>> table;
    table.reserve(a.data.size());
    for(int j=0;j<int(a.data.size());j++)if(U k=match_key(ft,a.data[j],false,m))
        table.emplace_back(k,j);
    sort(table.begin(),table.end());
    labels+=a.data.size()+b.data.size();
    for(auto& t:b.data)if(U k=match_key(ft,t,true,m)){
        auto q=lower_bound(table.begin(),table.end(),make_pair(k,-1));
        while(q!=table.end()&&q->first==k){
            full(ft,a.data[q->second],a.row,t,b.row);
            ++q;
        }
    }
}
int main(){
    Word inputs[6][2];
    for(auto& v:inputs)for(auto& x:v)for(int& i:x)require(bool(cin>>i));
    vector<Pair> pairs[3];
    for(int i=0;i<3;i++){
        int n;require(bool(cin>>n));
        for(int j=0;j<n;j++){
            int x,y;require(bool(cin>>x>>y));pairs[i].push_back({x,y});
            auto f=convert(x,vals[2*i]),g=convert(y,vals[2*i+1]);
            for(int t=1;t<37;t++)require(cor(f,t)+cor(g,t)==4*i-2);
        }
    }
    cout<<"rows "<<pairs[0].size()<<" "<<pairs[1].size()<<" "<<pairs[2].size()<<endl;
    int w,k;
    Catalogue cat[6][2];
    while(cin>>w>>k){
        require(0<=w&&w<6&&0<=k&&k<int(pairs[0].size()));
        auto tm=clock();
        int m=(w>=4);
        for(int j:{0,1})cat[w][j].make(inputs[w][j],m);
        labels=net=candidates=raw=success=0;
        fill(fail,fail+167,0);
        auto [a,b]=pairs[0][k];
        for(auto [c,d]:pairs[1])for(int i=(m?int(pairs[2].size()):1)-1;i>=0;i--){
            auto [e,f]=m?pairs[2][i]:Pair{-1,-1};
            int entries[]={a,b,c,d,e,f};
            Forms ft;ft.setup(entries);
            solve(ft,cat[w][0],cat[w][1],m);
        }
        U sum=0;for(int i=1;i<=166;i++)sum+=fail[i];require(sum==candidates);
        cout<<"join "<<w<<" "<<k<<" "<<labels<<" "<<net<<" "<<candidates<<" "<<raw<<" "<<success<<endl;
        cerr<<w<<" "<<k<<" "<<double(clock()-tm)/CLOCKS_PER_SEC;
        for(int i=1;i<=166;i++)if(fail[i])cerr<<" "<<i<<":"<<fail[i];
        cerr<<endl;
    }
    require(cin.eof());
}
