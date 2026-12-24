// Join arrays of complementary 37-sign rows in unrestricted positions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#include <ctime>
using namespace std;
using U=uint64_t;
using M=array<int,9>;
using Profile=array<M,2>;
using Six=array<int,6>;
using Block=array<int,2>;
static constexpr U low37=(1ULL<<37)-1;
static U mix(U x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
static void need(bool b){if(!b){cerr<<"bad condition "<<__builtin_LINE()<<endl;exit(1);}}
static int v37[12],dims[6]={1,1,5,11,11,13};
static int goals[6];
static vector<U> sets;
static map<U,int> names;
static U targets[5],weights[5][37];
static int pop(U x){return __builtin_popcountll(x);}
static int label(int word,int size,bool rev){
    U m=(size%3==1);
    for(int j=0;j<12;j++)if(word>>j&1)for(int h:{1,10,26})
        m|=U(1)<<(v37[(j+6*rev)%12]*h%37);
    need(pop(m)*2-37==size);
    auto p=names.emplace(m,int(sets.size()));
    if(p.second)sets.push_back(m);
    return p.first->second;
}
static int corr37(U x,U y,int j){return 37-2*pop(x^(((y>>j)|(y<<(37-j)))&low37));}
static void check37(int i,int j,int a){
    for(int t=1;t<37;t++)need(corr37(sets[i],sets[i],t)+corr37(sets[j],sets[j],t)==a);
}
static vector<array<U,5>> cross37;
static void initialize(){
    for(int d=0;d<5;d++)for(int j=0;j<37;j++){
        weights[d][j]=(d==0&&!j?0:mix(37*d+j+101));
        targets[d]+=weights[d][j]*U(d?-2:-18);
    }
    int n=sets.size();
    cross37.resize(n*n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        auto& tab=cross37[i*n+j];
        for(int k=0;k<37;k++){
            U val=corr37(sets[i],sets[j],k);
            for(int h=0;h<=4;h++)tab[h]+=val*weights[h][k];
        }
    }
    cout<<"rows "<<n<<endl;
}
using Step=array<unsigned char,9>;
using Key=array<int,14>;
struct Net{
    int t0=0,t1=0;
    vector<Block> terms;
    vector<Step> rows;
    int link=0;
    U hash=0;
};
struct Group{
    vector<Net> list;
    map<Key,int> dict;
    void make(const M& x,int k,Key& v,Step& sequence){
        if(k==9){
            auto y=dict.emplace(v,int(list.size()));
            if(y.second){
                Net s;s.t0=v[12];s.t1=v[13];
                for(int i=0;i<12;i++)if(v[i])s.terms.push_back({i,v[i]});
                list.push_back(s);
            }
            list[y.first->second].rows.push_back(sequence);
            return;
        }
        for(int i=0;i<6;i++)if(dims[i]==abs(x[k])&&goals[i]>0){
            int c=2*i;
            if(i==0&&v[12]>=goals[0])continue;
            if(i==4&&v[13]>=goals[4])continue;
            v[12]+=i==0;v[13]+=i==4;
            for(int h:{c,c+1}){
                int s=x[k]>0?1:-1;
                sequence[k]=h;
                v[h]+=s;
                make(x,k+1,v,sequence);
                v[h]-=s;
            }
            v[12]-=i==0;v[13]-=i==4;
        }
    }
};
static int word[12];
static U bil[5][12][12];
static void pairup(const Six& q){
    int n=sets.size();
    for(int i=0;i<6;i++)for(int j:{0,1})word[2*i+j]=q[i]<0?0:label(q[i],dims[i],j);
    need(int(sets.size())==n);
    for(int i=0;i<12;i++)for(int j=0;j<12;j++){
        auto& t=cross37[word[i]*n+word[j]];
        for(int d=0;d<5;d++)bil[d][i][j]=t[d];
    }
}
static U lowhash(const Net& s){
    U h=0;
    for(auto [i,a]:s.terms)for(auto [j,b]:s.terms)h+=a*b*bil[0][i][j];
    return h;
}
static U highhash(const Step& s,const M& x){
    U u=0;
    for(int i=0;i<9;i++)for(int d=1;d<=4;d++){
        int j=(i+d)%9;
        U h=bil[d][s[i]][s[j]];
        u+=(x[i]<0)==(x[j]<0)?h:-h;
    }
    return u;
}
static U lowpairs,highpairs,tried,assignments,matches;
static void check(const Step& x,const Step& y,const Profile& p){
    Step seq[2]={x,y};
    int a[2][333],c[2]{};
    for(int t=0;t<2;t++)for(int i=0;i<333;i++){
        int h=p[t][i%9]<0?-1:1;
        int b=(sets[word[seq[t][i%9]]]>>(i%37)&1)?1:-1;
        a[t][i]=h*b;c[t]+=h*b;
    }
    need(c[0]==1&&c[1]==1);
    highpairs++;
    for(int s=1;s<333;s++){
        int z=0;
        for(auto& r:a)for(int i=0;i<333;i++)z+=r[i]*r[(i+s)%333];
        if(z!=-2)return;
    }
    cout<<"solution\n";
    for(auto& r:a){
        for(int h:r)cout<<(h==1?'+':'-');
        cout<<endl;
    }
    exit(9);
}
static void go(const Profile& p,Group& a,Group& b){
    int bins[8192]{};
    int z=0;
    for(auto& s:a.list){
        s.hash=lowhash(s)+s.t0*mix(351)+s.t1*mix(352);
        int id=mix(s.hash)&8191;
        s.link=bins[id];bins[id]=++z;
    }
    tried+=z+b.list.size();
    for(auto& t:b.list){
        U h=targets[0]-lowhash(t)+(goals[0]-t.t0)*mix(351)+(goals[4]-t.t1)*mix(352);
        int k=bins[mix(h)&8191];
        for(;k;k=a.list[k-1].link)if(auto& s=a.list[k-1];s.hash==h&&s.t0+t.t0==goals[0]&&s.t1+t.t1==goals[4]){
            matches++;
            U m=s.rows.size(),n=t.rows.size();
            lowpairs+=m*n;assignments+=m+n;
            vector<pair<U,int>> table;table.reserve(m);
            for(int j=0;j<int(m);j++)table.push_back({highhash(s.rows[j],p[0]),j});
            sort(table.begin(),table.end());
            for(auto& v:t.rows){
                U goal=targets[1]+targets[2]+targets[3]+targets[4]-highhash(v,p[1]);
                auto pos=lower_bound(table.begin(),table.end(),make_pair(goal,-1));
                while(pos!=table.end()&&pos->first==goal){
                    check(s.rows[pos->second],v,p);pos++;
                }
            }
        }
    }
}

int main(){
    for(int i=0,j=1;i<12;i++,j=j*2%37)v37[i]=j;
    Profile prof[6];
    for(auto& p:prof){
        for(auto& r:p)for(int& x:r)need(bool(cin>>x));
        for(int i=0;i<9;i++){
            int e=0;
            for(auto& r:p)for(int j=0;j<9;j++)e+=r[j]*r[(j+i)%9];
            need(e==(i?-74:594));
        }
    }
    vector<Block> choices[3];
    for(int i=0;i<3;i++){
        int n;need(bool(cin>>n));
        for(int j=0;j<n;j++){
            int x,y;need(bool(cin>>x>>y));choices[i].push_back({x,y});
            for(int h=0;h<2;h++){
                int a=label(x,dims[2*i],h),b=label(y,dims[2*i+1],h);
                check37(a,b,4*i-2);
            }
        }
    }
    initialize();
    int w,k;
    while(cin>>w>>k){
        need(w>=0&&w<6&&k>=0&&k<int(choices[0].size()));
        auto& p=prof[w];
        int f=w>=4;
        goals[0]=goals[1]=5+f;goals[2]=goals[3]=4-2*f;goals[4]=goals[5]=f;
        static Group q[6][2];
        for(int i:{0,1})if(q[w][i].list.empty()){
            Step steps;Key temp{};
            q[w][i].make(p[i],0,temp,steps);
        }
        tried=lowpairs=highpairs=assignments=matches=0;
        auto tm=clock();
        auto [a,b]=choices[0][k];
        for(auto [c,d]:choices[1])for(int j=0;j<(f?int(choices[2].size()):1);j++){
            auto [e,g]=f?choices[2][j]:Block{-1,-1};
            pairup({a,b,c,d,e,g});
            go(p,q[w][0],q[w][1]);
        }
        cout<<"join "<<w<<" "<<k<<" "<<tried<<" "<<matches<<" "<<lowpairs<<" "<<assignments<<" "<<highpairs<<endl;
        cerr<<w<<" "<<k<<" "<<double(clock()-tm)/CLOCKS_PER_SEC<<endl;
    }
    need(cin.eof());
}
