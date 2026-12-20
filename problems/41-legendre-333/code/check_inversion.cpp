// Independent length-111 calculation under inversion and a common H3.
// The character has independent components of orders 3 and 37.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
using F=uint32_t;
using U=uint64_t;
using T=array<int,3>;
using Row=array<int,111>;
constexpr I p=1073740963,z=425148956,w=385690100;
void need(bool b){if(!b){cerr<<"invalid projection on line of inversion test\n";exit(2);}}
static F residue(I x){x%=p;return F(x<0?x+p:x);}
static F product(F a,F b){return F(U(a)*b%p);}
static int cls[37];
static F orbit[13][3];
static T ca,cb,A[6],B[12];
static int sa[3],sb[3];
static int count3(T a){return (abs(a[0])==3)+(abs(a[1])==3)+(abs(a[2])==3);}
static T rev(T a){return T{a[0],a[2],a[1]};}
static T digits(int i){return {2*(i%4)-3,2*(i/4%4)-3,2*(i/16)-3};}
static vector<T> letters(char c){
    vector<T> out;
    for(int i=0;i<64;i++){
        auto v=digits(i);
        if(v[0]+v[1]+v[2]==2*(c-'0')-9)out.push_back(v);
    }
    need(!out.empty()&&out.size()<=12);
    return out;
}
static void init(){
    F a=1,b=1;
    for(int i=0;i<37;i++)a=product(a,z);
    for(int i=0;i<3;i++)b=product(b,w);
    need(a==1&&b==1);
    cls[0]=12;
    int t=1;
    for(int i=0;i<36;i++){
        for(int j=0,u=1;j<3;j++,u=u*10%37){
            cls[u*t%37]=i%12;
        }
        t=2*t%37;
    }
    for(int j=0;j<37;j++,a=product(a,z)){
        b=a;
        for(int r=0;r<3;r++,b=product(b,w)){
            F& q=orbit[cls[j]][r];
            q=residue(I(q)+b);
        }
    }
}
static I value(int i,T x){
    I a=0;
    for(int j=0;j<3;j++)a+=I(x[j])*orbit[i][j];
    return a;
}
static vector<T> lefts[6],rights[12];
using Entries=map<F,vector<F>>;
static Entries lookup[10];
static U sizes[10],nb[10],tested[10],hits[10];
static void first(int i,int s,int c,I u,F code){
    if(s>3*(6-i)||s< -3*(6-i)||c>9)return;
    if(i==6){
        need(s==0);
        F x=residue(u);
        lookup[c][residue(668-I(product(x,x)))].push_back(code);
        sizes[c]++;
        return;
    }
    for(int k=0;k<int(lefts[i].size());k++){
        auto a=lefts[i][k];
        first(i+1,s-a[0],c+count3(a),u+value(i,a)+value(i+6,rev(a)),code*12+k);
    }
}
struct Half{F a,b,tag;};
static map<T,vector<Half>> second[2];
static constexpr int index0[2][6]={{0,3,4,7,8,11},{1,2,5,6,9,10}};
static void addhalf(int side,int j,T score,I a,I b,F tag){
    if(j==6){
        second[side][score].push_back({residue(a),residue(b),tag});return;
    }
    int i=index0[side][j];
    for(int k=0;k<int(rights[i].size());k++){
        auto v=rights[i][k];
        addhalf(side,j+1,T{score[0]+v[1],score[1]+v[2],score[2]+count3(v)},
                a+value(i,v),b+value((i+6)%12,rev(v)),tag*12+k);
    }
}
static void actual(int c,F x,F y,F a){
    for(int j=5;j>=0;j--){
        A[j]=lefts[j].at(a%12);a/=12;
        int r=index0[0][j],s=index0[1][j];
        B[r]=rights[r].at(x%12);B[s]=rights[s].at(y%12);
        x/=12;y/=12;
    }
    Row l{},r{};
    T u{},v{};
    for(int i=0;i<111;i++){
        int j=cls[i%37],t=i%3;
        u[t]+=l[i]=(j==12?ca:j<6?A[j]:rev(A[j-6]))[t];
        v[t]+=r[i]=(j==12?cb:B[j])[t];
    }
    for(int i=0;i<3;i++)need(u[i]==sa[i]&&v[i]==sb[i]);
    tested[c]++;
    for(int s=0;s<111;s++){
        int q=0;
        for(int i=0;i<111;i++)q+=l[i]*l[(i+s)%111]+r[i]*r[(i+s)%111];
        if(q!=(s?-6:662))return;
    }
    hits[c]++;
    cout<<"match";
    for(const auto& a:{l,r}){
        cout<<" ";for(int x:a)cout<<(x+3)/2;
    }
    cout<<endl;
}
static constexpr F mask=(1u<<20)-1;
static U present[(mask+1)/64];
static void find_matches(int c){
    fill(begin(present),end(present),U(0));
    for(auto& [k,v]:lookup[c])present[(k&mask)/64]|=U(1)<<(k&63);
    for(auto& [t,list]:second[1]){
        T req{(sb[1]-cb[1])/3-t[0],(sb[2]-cb[2])/3-t[1],18-2*c-t[2]};
        auto it=second[0].find(req);
        if(it==second[0].end())continue;
        nb[c]+=list.size()*U(it->second.size());
        for(const auto& a:it->second)for(const auto& b:list){
            F h=product(a.a+b.a,a.b+b.b);
            if(!(present[(h&mask)/64]>>(h&63)&1))continue;
            auto l=lookup[c].find(h);
            if(l!=lookup[c].end())for(F idx:l->second)actual(c,a.tag,b.tag,idx);
        }
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int k;string x,y;
    need(bool(cin>>k>>x>>y)&&x.size()==6&&y.size()==13);
    need(k==16||k==256||k==268);
    int h=(y[0]-'0')*2-9;
    need(h==1||(k!=16&&h==-5));
    ca=k==16?T{3,-1,-1}:T{-1,1,1};
    cb=k==16?T{1,1,-1}:k==256?T{-1,-1,h+2}:T{-1,h+2,-1};
    T a=k==16?T{3,-1,-1}:k==256?T{11,-5,-5}:T{-13,7,7};
    T b=k==16?T{-11,-5,17}:k==256?T{-13,5,9}:T{-7,-3,11};
    copy(a.begin(),a.end(),sa);copy(b.begin(),b.end(),sb);
    init();
    for(int j=0;j<6;j++)lefts[j]=letters(x[j]);
    for(int j=0;j<12;j++)rights[j]=letters(y[j+1]);
    first(0,(sa[0]-ca[0])/6,0,value(12,ca),0);
    addhalf(0,0,T{},0,0,0);addhalf(1,0,T{},value(12,cb),value(12,rev(cb)),0);
    U v=0,u=0;
    for(int c=0;c<10;c++)if(sizes[c]){
        find_matches(c);v+=tested[c];u+=hits[c];
        cout<<"split "<<c<<" "<<sizes[c]<<" "<<nb[c]<<" "<<v<<" "<<u<<endl;
    }
}
