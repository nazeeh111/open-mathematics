// All projected minority patterns of total weight at most K.
#include "circle.hpp"
#include <map>
#include <string>
using L=array<int,3>;
using Column=array<L,3>;
using Pattern=array<Column,12>;
using CostLists=array<vector<Column>,10>;
static map<L,CostLists> lifts;
static Pattern word;
static L target[12];
static int needcost[13],K,fid,lower;
static int powers[36];
static Screen<111> sieve;
static U nall[10],exam[10],pass[10],bad[10],blind[10];
static int cost(L x){return abs(x[0])+abs(x[1])+abs(x[2]);}
static L normal(L x){
    auto y=x;sort(y.begin(),y.end());
    for(int& t:x)t-=y[1];
    return x;
}
static void prepare(){
    vector<L> labels;
    for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++){
        L w{a,b,c};
        if(normal(w)==w&&cost(w)<=3)labels.push_back(w);
    }
    need(labels.size()==37);
    for(auto a:labels)for(auto b:labels)for(auto c:labels){
        L v;for(int i=0;i<3;i++)v[i]=a[i]+b[i]+c[i];
        lifts[normal(v)][cost(a)+cost(b)+cost(c)].push_back({a,b,c});
    }
    for(int j=0,x=1;j<36;j++,x=x*2%37)powers[j]=x;
    sieve.init(10);
}
// S3 together with rotations of the 36 exponent positions when the
// order-37 defect vanishes. With fixed nonzero defect use S3 only.
static bool canonical(){
    L o{0,1,2};
    do{
        for(int i=0;i<3;i++)for(int j=0;j<36;j++){
            int a=word[j%12][i][j/12],b=word[j%12][o[i]][j/12];
            if(a!=b){if(a<b)return false;goto nextper;}
        }
        nextper:;
    }while(next_permutation(o.begin(),o.end()));
    if(fid)return true;
    for(int r=1;r<36;r++){
        for(int j=0;j<36;j++){
            int u=(r+j)%36;
            L a{},b{};
            for(int i=0;i<3;i++){
                a[i]=word[j%12][i][j/12];b[i]=word[u%12][i][u/12];
            }
            sort(a.begin(),a.end());sort(b.begin(),b.end());
            if(a<b)return false;
            if(a>b)break;
        }
    }
    return true;
}
static void visit(int k){
    nall[k]++;
    if(!k||!canonical())return;
    exam[k]++;
    Word<111> z{},out{};
    bool same=true;
    for(int j=0;j<36;j++)for(int i=0;i<3;i++){
        int a=word[j%12][i][j/12];
        z[(37*i+75*powers[j])%111]=a;
        if(a!=word[j%12][0][j/12])same=false;
    }
    int r=same?-2:sieve.test(z,out);
    if(r==0)return;
    if(r==1)pass[k]++;
    if(r==-1)bad[k]++;
    if(r==-2)blind[k]++;
    cout<<"keep "<<fid<<" "<<k<<" "<<r;
    for(int x:z)cout<<" "<<x;
    if(r==1)for(int x:out)cout<<" "<<x;
    cout<<"\n";
}
static const CostLists* groups[12];
static void rec(int i,int k){
    if(i==12){if(k>=lower)visit(k);return;}
    for(int m=cost(target[i]);m<=K-k-needcost[i+1];m++)
        for(const auto& e:(*groups[i])[m]){
            word[i]=e;
            rec(i+1,k+m);
        }
}
int main(int argc,char**argv){
    need(argc==3);lower=atoi(argv[1]);K=atoi(argv[2]);need(K>=1&&lower>=0&&lower<=K&&K<=8);
    prepare();string key;
    while(cin>>key){
        int id=-1,base=-1;need(key=="case"&&bool(cin>>id>>base));fid=id;
        for(int i=0;i<36;i++)need(bool(cin>>target[i%12][i/12]));
        for(int i=11;i>=0;i--){
            need(target[i]==normal(target[i]));
            needcost[i]=needcost[i+1]+cost(target[i]);
            groups[i]=&lifts.at(target[i]);
        }
        need(base==needcost[0]&&base<=K);
        rec(0,0);
    }
    need(cin.eof());
    for(int i=0;i<=K;i++)cout<<"row "<<i<<" "<<nall[i]<<" "<<exam[i]<<" "<<pass[i]<<" "<<bad[i]<<" "<<blind[i]<<"\n";
}
