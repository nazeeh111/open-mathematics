// A separate calculation of the projected lists under both lag reflections.
// Index the six mixed lags in their actual order. For the second join
// put both residue pairs and margins into a single, unoriented frame.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=uint64_t;
using V=array<int,13>;
using T=array<int,3>;
using Q=array<int,7>;
using P=pair<string,string>;
int cls[37],n[9][3];
T S[17],permute[17];
void check(bool t){if(!t){cerr<<"projected list check failed\n";exit(2);}}
static int m(int v){return (v+27)%3;}
static V unpack(I x){
    V a{};
    for(auto& q:a){q=int(x%8)-3;x/=8;check(q<=3);}
    check(x==0);return a;
}
static V shift(V a,int s){
    rotate(a.begin(),a.begin()+s,a.begin()+12);
    return a;
}
struct Difference{
    V r,p,res;Q value;
    Difference(I a,I b,int h){
        r=unpack(a);p=unpack(b);
        for(int j=0;j<12;j++)res[j]=-r[j]-p[j];
        int hit=0;
        for(int k=-3;k<=3;k+=2){
            int i=k+2*r[12],l=k+2*p[12];
            auto t=permute[h];
            if(abs(i)>3||abs(l)>3)continue;
            if(m(S[h][t[0]]-i)||m(S[h][t[1]]-k)||m(S[h][t[2]]-l))continue;
            res[12]=i+k+l;hit++;
        }
        check(hit==1);
        // Twice the mixed norm as the sum of three real correlations.
        for(int i=0;i<=6;i++){
            int d=i==6?0:(1<<i),sum=0;
            for(int j=0;j<37;j++){
                int v=cls[j],w=cls[(j+d)%37];
                sum+=r[v]*r[w]+p[v]*p[w]+(r[v]-p[v])*(r[w]-p[w]);
            }
            value[i]=sum;
        }
    }
    string lift(int t,const V& a,int d)const{
        string s;
        for(int j=0;j<13;j++){
            int u=j==12?12:(j+d)%12;
            int z=a[j]-2*r[u]-2*p[u];
            check(m(z)==0);
            T x{};
            for(int k=0;k<3;k++)x[permute[t][k]]=z/3+2*(k==0?r[u]:k==1?0:p[u]);
            for(int f:x){
                if(abs(f)>3)return "";
                check(f%2!=0);s.push_back('0'+(3+f)/2);
            }
        }
        return s;
    }
};
static int code(const V& x,int k){
    int w=x[12]+5;
    for(int j=0;j<12;j++)w=3*w+m(x[(k+j)%12]);
    return w;
}
static inline I key(int a,int b){return (I(a)<<24)+b;}
static I least(const V& a,const V& b){
    int u[12],v[12];
    for(int i=0;i<12;i++){u[i]=code(a,i);v[i]=code(b,i);}
    I ans=~I(0);
    for(int i=0;i<12;i++)for(int j:{i,(i+6)%12})
        ans=min({ans,key(u[i],v[j]),key(v[j],u[i])});
    return ans;
}
struct Match{
    int x,y,d,q,l,h;
};
vector<Difference> data0[17];
unordered_map<I,vector<Match>> requested;
set<P> result[9];
int t1(int q){return q==8?14:q*2;}
int t2(int q){return q==8?16:q*2+1;}
void match(int q){
    int t=t1(q),u=t2(q);
    map<Q,vector<int>> index;
    auto& A=data0[t];auto& B=data0[u];
    for(int i=0;i<int(A.size());i++)index[A[i].value].push_back(i);
    for(int j=0;j<int(B.size());j++){
        Q v=B[j].value;
        for(int& k:v)k=-k;
        v[6]+=334;
        for(int d=0;d<12;d++){
            auto it=index.find(v);
            if(it!=index.end())for(int i:it->second){
                const V& p=A[i].res;
                V r=shift(B[j].res,d);
                requested[least(p,r)].push_back({i,j,d,q,code(p,0),code(r,0)});
                ++n[q][0];
            }
            rotate(v.begin(),v.begin()+1,v.begin()+6);
        }
    }
}
static void confirm(const string& x,const string& y,int q){
    int c[111]{};
    for(int h=0;h<2;h++){
        auto& word=h?y:x;
        int a[111];T s{};
        for(int j=0;j<111;j++){
            s[j%3]+=a[j]=2*(word[3*cls[j%37]+j%3]-'0')-3;
        }
        check(s==S[h?t2(q):t1(q)]);
        for(int i=0;i<111;i++)for(int j=0;j<111;j++)c[(i+111-j)%111]+=a[i]*a[j];
    }
    for(int i=0;i<111;i++)check(c[i]==668*(i==0)-6);
}
void restore(const V& a,const V& b,const vector<Match>& jobs){
    int l[12],r[12];for(int i=0;i<12;i++){l[i]=code(a,i);r[i]=code(b,i);}
    for(const Match& u:jobs)for(int i=0;i<12;i++)if(l[i]==u.l)for(int j:{i,(i+6)%12})if(r[j]==u.h){
        int q=u.q,p=t1(q),t=t2(q);
        n[q][1]++;
        string s=data0[p][u.x].lift(p,shift(a,i),0);
        string v=data0[t][u.y].lift(t,shift(b,j),u.d);
        if(!s.empty()&&!v.empty()){
            ++n[q][2];confirm(s,v,q);
            result[q].emplace(s,v);
        }
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    cls[0]=12;
    for(int j=0,k=1;j<36;j++,k=k*2%37)cls[k]=j%12;
    for(int t=0;t<17;t++){
        for(int& j:S[t])check(bool(cin>>j));
        for(int& j:permute[t])check(bool(cin>>j)&&j>=0&&j<3);
        int h;check(bool(cin>>h)&&h>=0);
        for(int j=0;j<h;j++){
            I r,p,k;check(bool(cin>>r>>p>>k));data0[t].emplace_back(r,p,t);
        }
    }
    for(int q=0;q<9;q++)match(q);
    V a{},b{};int total=0;
    while(cin>>a[12]){
        for(int j=0;j<12;j++)check(bool(cin>>a[j]));
        char c;check(bool(cin>>c>>b[12])&&c=='|');
        for(int j=0;j<12;j++)check(bool(cin>>b[j]));
        ++total;
        auto it=requested.find(least(a,b));
        if(it!=requested.end()){
            restore(a,b,it->second);restore(b,a,it->second);
        }
    }
    check(cin.eof()&&total==1777795);
    for(int q=0;q<9;q++){
        for(auto& e:result[q])cout<<e.first<<" "<<e.second<<"\n";
        cout<<"check "<<q;
        for(int i:n[q])cout<<" "<<i;
        cout<<" "<<result[q].size()<<"\n";
    }
}
