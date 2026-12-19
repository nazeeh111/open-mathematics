// Check the first-vector lists independently, including the orbit weights.
#include "even_ball.hpp"
#include <fstream>
#include <bitset>
using namespace independent;
using namespace std;
static Margins possible;
static bitset<168*385*385> nine;
static int index9(const Triple& v,int n){
    // Lag 1, lag 4 and lag 7 in the ordinary length-nine array
    // whose entries at 6,7,8 have been subtracted within their classes.
    int a=v[0][0],b=v[1][0],c=v[2][0],d=v[0][1],e=v[1][1],f=v[2][1];
    int r=a*b+b*c+c*d+d*e+e*f;
    int u=a*e+b*f+f*a;
    int t=a*c+b*d+c*e+d*f;
    ensure(n>=0&&n<=166&&abs(r-t)<=192&&abs(u-t)<=192);
    return (n*385+(r-t)+192)*385+(u-t)+192;
}
static void table9(){
    vector<P> parts[167];
    for(int i=-15;i<=15;i++)for(int j=-15;j<=15;j++){
        int n=norm(i,j);if(n<=166)parts[n].push_back({i,j});
    }
    for(int n=1;n<=166;n++)for(int i=0;i<=n;i++)if(!parts[i].empty())
       for(int j=0;i+j<=n;j++){
           int k=n-i-j;
           if(parts[j].empty()||parts[k].empty())continue;
           for(P a:parts[i])for(P b:parts[j])for(P c:parts[k]){
               if(rem(a[0]+a[1]+b[0]+b[1]+c[0]+c[1])==1)
                   nine.set(nine.size()-1-index9({a,b,c},n));
           }
       }
}
static C center{};
static int tag;
static bool admit(const V& v){
    if(tag==0)return true;
    Triple x{};
    for(int t=0;t<3;t++)for(int h=0;h<2;h++){
        int a=center[t*2+h];
        for(int j=0;j<6;j++)a+=2*v[18*h+6*t+j];
        x[t][h]=a;
    }
    int l=norm(x[0])+norm(x[1])+norm(x[2]);
    return l&&l<=166&&nine.test(index9(x,l));
}
static array<Z,46> in{},good{},mass{},reps{};
struct Check {
    int cap;
    void operator()(const V& v)const{
        int q=0;
        for(int i=0;i<18;i++){
           ensure(abs(v[i])<1000&&abs(v[18+i])<1000);
           q+=norm(v[i],v[i+18]);if(q>cap)return;
        }
        ++in[q];
        if(possible.mask(v)&&admit(v))++good[q];
    }
};
static System test;
static vector<Action> ops;
static void load(const char* file,int low,int high){
    ifstream f(file);
    string label,word;
    int mask=0;
    vector<W> all;
    C value=test.value(expand(center));
    while(f>>label){
        if(label=="done"){
            Z m=-1;string t;
            while(f>>t)m=stoll(t);
            ensure(m==Z(all.size()));break;
        }
        int q=stoi(label);
        ensure(q>=low&&q<=high&&bool(f>>mask>>word));
        W w=encode(word);
        V x=unpack(w);
        ensure(energy(x)==q&&mask&&possible.mask(x)==mask&&admit(x));
        ensure(test.value(x)==value);
        int fixes=0;
        // Test minimality in the explicitly enumerated group. The
        // stabilizer, including the identity, gives the orbit length.
        for(auto& op:ops){
            int cmp=0;
            for(int i=0;!cmp&&i<18;i++)
                cmp=int(op.table[i][w[op.at[i]]])-int(w[i]);
            ensure(cmp>=0);
            fixes+=cmp==0;
        }
        ensure(fixes>0&&int(ops.size())%fixes==0);
        mass[q]+=ops.size()/fixes;
        ++reps[q];all.push_back(w);
    }
    ensure(label=="done");
    sort(all.begin(),all.end());
    ensure(adjacent_find(all.begin(),all.end())==all.end());
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    ensure(bool(cin>>tag)&&tag>=0&&tag<=4&&argc==(tag?2:3));
    for(int& t:center)ensure(bool(cin>>t)&&abs(t)<=1);
    possible.init();if(tag)table9();
    Basis basis;basis.read();test.read();
    for(int k=0;k<6;k++)if(tag||k%2==0)for(int d=0;d<9;d++){
        Action a;
        if(a.prepare(k,d,center,tag?0:1))ops.push_back(a);
    }
    int cap=tag?40+(tag==3):45;
    load(argv[1],0,tag?cap:40);
    if(!tag)load(argv[2],41,45);
    Check check{cap};
    Ball<Check> ball(basis,check);
    ball.run(expand(center),cap);
    cout<<"checked "<<tag<<" "<<ops.size()<<" "<<ball.visits<<" "<<ball.leaves<<"\n";
    for(int i=0;i<=cap;i++)cout<<i<<" "<<in[i]<<" "<<good[i]<<" "<<mass[i]<<" "<<reps[i]<<"\n";
    cout.flush();ensure(good==mass);
}
