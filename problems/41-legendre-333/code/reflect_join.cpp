// Join projected mixed correlations and the order-three margin catalogue.
#include "ortho.hpp"
#include <set>
#include <unordered_map>
using Tot=array<int,3>;
static const Tot sums[17]={
    {-1,-1,3},
    {-11,-5,17},
    {-5,3,3},
    {-15,3,13},
    {-5,1,5},
    {-13,-1,15},
    {-5,-1,7},
    {-15,5,11},
    {-5,-3,9},
    {-9,-5,15},
    {-5,-5,11},
    {-13,5,9},
    {-7,-3,11},
    {-13,7,7},
    {-9,-1,11},
    {-11,1,11},
    {-7,-5,13}
};
static const Tot order0[17]={
    {0,2,1},
    {0,2,1},
    {0,2,1},
    {0,2,1},
    {1,2,0},
    {0,1,2},
    {0,1,2},
    {1,2,0},
    {0,2,1},
    {0,1,2},
    {0,2,1},
    {0,2,1},
    {0,2,1},
    {0,2,1},
    {0,1,2},
    {0,1,2},
    {0,2,1}
};
static int type[2];
static U stats[12]{};
static int residue[19];
static Vec rotate(const Vec& a,int k){
    Vec b=a;
    for(int i=0;i<12;i++)b[i]=a[(i+k)%12];
    return b;
}
static int mod(int x){return (x%3+3)%3;}
static int central(int t,const Vec& r,const Vec& p){
    int count=0,v=0;
    auto h=order0[t];
    for(int a:{-3,-1,1,3}){
        Tot c{};c[h[0]]=a+2*r[12];c[h[1]]=a;c[h[2]]=a+2*p[12];
        bool ok=true;
        for(int i=0;i<3;i++)if(abs(c[i])>3||(c[i]-sums[t][i])%6)ok=false;
        if(ok){v=c[0]+c[1]+c[2];count++;}
    }
    need(count==1&&(v==1||v==7||v==-5));
    return v;
}
static int trits(const Vec& r,const Vec& p,int v){
    int z=(v+5)/6;
    for(int i=0;i<12;i++)z=3*z+mod(2*(r[i]+p[i]));
    return z;
}
struct Entry{
    int c,energy;
    Vec r,p;
    Six corr;
    void fill(int side,U a,U b,U neg){
        r=unpack(a);p=unpack(b);
        int t=type[side];
        Tot or0=order0[t],s=sums[t];
        need(2*mass(r)==s[or0[0]]-s[or0[1]]&&2*mass(p)==s[or0[2]]-s[or0[1]]);
        c=central(t,r,p);
        energy=norm2(r)+norm2(p)-dot(r,p,0);
        need(energy>=4&&energy<=163&&energy%3==1);
        Six f{};
        for(int l=0;l<6;l++){
            int k=gen[l],v=dot(r,p,k);
            need(v==dot(p,r,k));
            f[l]=v-dot(r,r,k)-dot(p,p,k);
            corr[l]=-f[l];
        }
        need(neg==key(f));
    }
};
struct Match{U a,b,c,d;int next;};
static vector<Match> matches;
static unordered_map<U,int> table;
static inline U index2(int a,int b){return (U(a)<<21)|b;}
static void join(const Entry& x,const Entry& y){
    stats[2]++;
    if(x.energy+y.energy!=167)return;
    int r=trits(x.r,x.p,x.c);
    for(int i=0;i<12;i++){
        bool ok=true;
        for(int j=0;j<6;j++)if(x.corr[j]+y.corr[(j+i)%6]){ok=false;break;}
        if(!ok)continue;
        auto f=rotate(y.r,i),g=rotate(y.p,i);
        U k=index2(r,trits(f,g,y.c));
        int& h=table[k];
        matches.push_back({pack(x.r),pack(x.p),pack(f),pack(g),h});
        need(matches.size()<10000000);
        h=int(matches.size());stats[3]++;
    }
}
static void lists(){
    unordered_map<U,vector<Entry>> first;
    for(int side=0;side<2;side++){
        int len;need(bool(cin>>len)&&len>=0);
        stats[side]=len;
        for(int i=0;i<len;i++){
            U a,b,k;need(bool(cin>>a>>b>>k));
            Entry z;z.fill(side,a,b,k);
            if(!side){first[k].push_back(z);continue;}
            auto p=first.find(key(z.corr));
            if(p!=first.end())for(auto& x:p->second)join(x,z);
        }
    }
    stats[4]=table.size();
}
using Words=pair<string,string>;
static set<Words> projected;
static string row(int t,const Vec& x,const Vec& r,const Vec& p){
    string w;
    auto order=order0[t];Tot total{};
    for(int j=0;j<13;j++){
        Tot d{};
        int hi=x[j]-2*(r[j]+p[j]);
        need(hi%3==0);hi/=3;
        d[order[0]]=hi+2*r[j];d[order[1]]=hi;d[order[2]]=hi+2*p[j];
        for(int k=0;k<3;k++){
            if(abs(d[k])>3)return "";
            need(d[k]%2!=0);
            w+=char('0'+(d[k]+3)/2);total[k]+=d[k]*(j==12?1:3);
        }
    }
    need(total==sums[t]);return w;
}
static int res(const Vec& x,int k){
    int h=(x[12]+5)/6;
    for(int j=0;j<12;j++)h=h*3+residue[9+x[(j+k)%12]];
    return h;
}
static void checkpair(const Vec& a,const Vec& b){
    int l[12],r[12];
    for(int j=0;j<12;j++){l[j]=res(a,j);r[j]=res(b,j);}
    for(int i=0;i<12;i++)for(int j:{i,(i+6)%12}){
        auto p=table.find(index2(l[i],r[j]));if(p==table.end())continue;
        Vec x=rotate(a,i),y=rotate(b,j);
        for(int h=p->second;h;){
            stats[6]++;
            auto t=matches[h-1];h=t.next;
            string s=row(type[0],x,unpack(t.a),unpack(t.b));if(s.empty())continue;
            string v=row(type[1],y,unpack(t.c),unpack(t.d));if(v.empty())continue;
            ++stats[7];
            projected.insert({s,v});
        }
    }
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    need(argc==2);int a=atoi(argv[1]);need(a>=0&&a<=8);
    type[0]=a==8?14:2*a;type[1]=a==8?16:2*a+1;
    prepare();
    for(int i=0;i<19;i++)residue[i]=i%3;
    lists();
    Vec x{},y{};
    while(cin>>x[12]){
        for(int j=0;j<12;j++)need(bool(cin>>x[j]));
        char c;need(bool(cin>>c>>y[12])&&c=='|');
        for(int j=0;j<12;j++)need(bool(cin>>y[j]));
        ++stats[5];
        checkpair(x,y);checkpair(y,x);
    }
    need(cin.eof()&&stats[5]==1777795);
    stats[8]=projected.size();
    for(auto& p:projected)cout<<p.first<<" "<<p.second<<"\n";
    cout<<"done "<<a;
    for(int i=0;i<=8;i++)cout<<" "<<stats[i];
    cout<<endl;
}
