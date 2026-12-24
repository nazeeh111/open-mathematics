// Independent tests on centered arrays containing a role of weight 18
// without a multiplier of order three. Test all reflection choices in
// the first pair and use actual 37-bit masks for the remaining rows.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using Duo=array<U,2>;
using Row=array<int,18>;
using Col=array<int,4>;
static void require(bool t){if(!t)abort();}
static int mod(int a){return (a%37+37)%37;}
static U times(U x,int u){
    U y=0;while(x){y|=U(1)<<mod(__builtin_ctzll(x)*u);x&=x-1;}return y;
}
static int moment(U b,int p){
    int t=0;
    for(int j=0;j<37;j++){
        int v=(b>>j&1)?-1:1;
        for(int k=0;k<p;k++)v=mod(v*j);
        t+=v;
    }
    return mod(t);
}
struct Name{
    U support,reverse;
    int third,fifth;
    explicit Name(U x):support(x),reverse(times(x,-1)),third(moment(x,3)),fifth(moment(x,5)){}
};
using Template=array<Name,2>;
static vector<Template> table[3];
static void load(istream& f){
    for(int g=0;g<3;g++){
        string label;int tag,n;
        require(bool(f>>label>>tag>>n)&&label=="catalogue"&&tag==g);
        set<Duo> seen;
        for(int j=0;j<n;j++){
            U a,b;require(bool(f>>a>>b));
            if(moment(a,2)||moment(b,2)||moment(a,4)||moment(b,4))continue;
            if(g==0){
                if(times(a,10)!=a||times(b,10)!=b){
                    seen.insert({a,b});seen.insert({b,a});
                }
            }else for(int k=1;k<37;k++)
                seen.insert({min(times(a,k),times(a,-k)),min(times(b,k),times(b,-k))});
        }
        for(auto [a,b]:seen)table[g].push_back({Name(a),Name(b)});
        require(int(table[g].size())==(g==0?8:g==1?72:24));
    }
}
static Row w,t;
static vector<int> first,others;
static int dims[]={1,1,5,11,11,13},counts[6],m;
static U masks[18],tried,passed,full,rejects[167];
static int ahead(int i,int j){return i/9*9+(i+j)%9;}
static Col coeff[18];
static void exact(){
    full++;
    int row[2][333]{};
    for(int j=0;j<333;j++)for(int a=0;a<2;a++){
        int i=9*a+j%9;
        row[a][j]=((masks[i]>>(j%37)&1)?-1:1)*(w[i]<0?-1:1);
    }
    for(int space=1;space<=166;space++){
        int c=0;
        for(int i=0;i<333;i++)for(auto& a:row)c+=a[i]*a[(i+space)%333];
        if(c!=-2){rejects[space]++;return;}
    }
    cout<<"solution\n";
    for(auto& a:row){
        for(int v:a)cout<<(v<0?'-':'+');
        cout<<endl;
    }
    exit(9);
}
static void last(const Template& u,const Template& v,Col y,int index){
    if(index==int(others.size())){
        for(int x:y)if(x%37)return;
        exact();return;
    }
    int i=others[index];
    const auto& z=(t[i]>=4?v:u)[t[i]&1];
    require(!z.fifth);
    for(int sign:{1,-1}){
        Col s=y;
        for(int j=0;j<4;j++)s[j]+=sign*coeff[i][j]*z.third;
        masks[i]=sign==1?z.support:z.reverse;
        last(u,v,s,index+1);
    }
}
static void solve(const Template& p){
    int n=first.size();
    Col five{},three{};
    auto change=[&](int r,int sign,int step){
        int i=first[r];const Name& a=p[t[i]];
        for(int j=0;j<4;j++){
            five[j]+=coeff[i][j]*a.fifth*sign*step;
            three[j]+=coeff[i][j]*a.third*sign*step;
        }
        masks[i]=sign==1?a.support:a.reverse;
    };
    for(int i=0;i<n;i++)change(i,1,1);
    tried+=1<<n;
    for(int k=0;k<1<<n;k++){
        if(k){
            int v=__builtin_ctz(k);
            change(v,((k^(k>>1))>>v&1)?-1:1,2);
        }
        if(five[0]%37||five[1]%37||five[2]%37||five[3]%37)continue;
        passed++;
        for(auto& a:table[1]){
            if(m==2)last(a,a,three,0);
            else for(auto& b:table[2])last(a,b,three,0);
        }
    }
}
static void arrange(int i){
    if(i==18){
        first.clear();others.clear();
        for(int j=0;j<18;j++)(t[j]<2?first:others).push_back(j);
        if(t[first[0]]!=0)return;
        for(auto& p:table[0])solve(p);
        return;
    }
    for(int j=0;j<2*m;j++)if(counts[j]&&dims[j]==abs(w[i])){
        t[i]=j;counts[j]--;arrange(i+1);counts[j]++;
    }
}
int main(int argc,char**argv){
    require(argc==2);ifstream db(argv[1]);
    load(db);
    for(int k=0;k<6;k++){
        for(int& v:w)require(bool(cin>>v));
        for(int i=0;i<18;i++)for(int d=1;d<=4;d++)
            coeff[i][d-1]=(w[i]<0?-1:1)*(w[ahead(i,9-d)]-w[ahead(i,d)]);
        m=2+(k>=4);
        counts[0]=counts[1]=m+3;
        counts[2]=counts[3]=8-2*m;
        counts[4]=counts[5]=m-2;
        fill(rejects,rejects+167,0);
        tried=passed=full=0;
        arrange(0);
        cout<<k<<" "<<tried<<" "<<passed<<" "<<full;
        U sum=0;
        for(int i=1;i<=166;i++)if(rejects[i]){
            sum+=rejects[i];
            cout<<" "<<i<<":"<<rejects[i];
        }
        require(sum==full);
        cout<<endl;
    }
}
