// Recover the signs of the constant triples by linear equations modulo 9.
// Input as for core_mask.cpp, followed by the entire core_mask transcript.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Goal=array<int,7>;
struct Vec{U a=0,b=0;};
static void need(bool x){if(!x){cerr<<"invalid lift data\n";abort();}}
static int tr(int x){int r=x%3;return r<0?r+3:r;}
static Vec unit(int i,int x){int r=tr(x);return {U(r==1)<<i,U(r==2)<<i};}
static Vec opp(Vec v){return {v.b,v.a};}
static Vec sum3(Vec x,Vec y){
 U u=x.a^y.a,v=x.b^y.b;
 return {(u&~v)|(x.b&y.b),(v&~u)|(x.a&y.a)};
}
static int val(Vec v,int i){return int((v.a>>i)&1)-int((v.b>>i)&1);}
static bool any(Vec v,int i){return ((v.a|v.b)>>i)&1;}
static int h,m,orbit[37];
static int centers[]={1,1,-1,0,1,1};
static vector<Goal> target;
static int who[55],where0[55],var[222],w[222],signs[222];
static U allowed,visits,consistent,attempts,nonzero,ordered,exact,rankhist[56];
static Vec kernel[55];
static void finish(Vec z){
 ++nonzero;
 Goal counts{};
 for(int i=0;i<222;i++){
    signs[i]=w[i];
    if(!signs[i])signs[i]=3*val(z,var[i]);
    counts[3*(i/111)+i%3]+=signs[i];
 }
 counts[6]=signs[111]/3;
 need(abs(counts[6])==1);
 U a=allowed;
 while(a&&counts!=target[__builtin_ctzll(a)])a&=a-1;
 if(!a)return;
 ++ordered;
 for(int s=0;s<111;s++){
    int p=0;
    for(int j=0;j<111;j++){
       int i=(j+s)%111;
       p+=signs[j]*signs[i]+signs[111+j]*signs[111+i];
    }
    if(p!=(s?-6:662))return;
 }
 ++exact;
 cout<<"project";
 for(int s=0;s<2;s++){
    cout<<" ";for(int j=0;j<111;j++)cout<<(signs[111*s+j]+3)/2;
 }
 cout<<"\n";
}
static void assign(int n,Vec z){
 if(!n){
    ++attempts;
    if((z.a|z.b)==(U(1)<<55)-1)finish(z);
    return;
 }
 assign(n-1,sum3(z,kernel[n-1]));
 assign(n-1,sum3(z,opp(kernel[n-1])));
}
static void solve(const string& v){
 int rows=55+int(v.size());
 need(rows<=64);
 Vec eq[64];
 for(int s=1;s<=55;s++){
    int c=-6;
    for(int j=0;j<111;j++){
       int i=(j+s)%111;
       c-=w[j]*w[i]+w[111+j]*w[111+i];
    }
    need(c%3==0);
    Vec u=unit(55,c/3);
    for(int k=0;k<55;k++){
       int start=111*(who[k]/111),j=who[k]%111;
       int t=w[start+(j+s)%111]+w[start+(j+111-s)%111];
       Vec q=unit(k,t);u.a|=q.a;u.b|=q.b;
    }
    eq[s-1]=u;
 }
 for(int i=0;i<int(v.size());i++){
    Vec u=unit(55,v[i]-'0');
    for(int k=0;k<55;k++)if(where0[k]==i)u.a|=U(1)<<k;
    need(__builtin_popcountll(u.a&((U(1)<<55)-1))==h);
    eq[55+i]=u;
 }
 int pivot[55],freev[55],r=0,f=0;
 for(int i=0;i<55;i++){
    int k=r;while(k<rows&&!any(eq[k],i))++k;
    if(k==rows){freev[f++]=i;continue;}
    swap(eq[r],eq[k]);
    if(val(eq[r],i)<0)eq[r]=opp(eq[r]);
    for(k=0;k<rows;k++)if(k!=r&&any(eq[k],i))
        eq[k]=sum3(eq[k],val(eq[k],i)>0?opp(eq[r]):eq[r]);
    pivot[r++]=i;
 }
 need(f+r==55);
 for(int i=r;i<rows;i++)if(any(eq[i],55))return;
 ++consistent;++rankhist[f];
 Vec x{};
 for(int i=0;i<r;i++)x=sum3(x,unit(pivot[i],val(eq[i],55)));
 for(int j=0;j<f;j++){
    Vec y=unit(freev[j],1);
    for(int i=0;i<r;i++)y=sum3(y,unit(pivot[i],-val(eq[i],freev[j])));
    kernel[j]=y;
 }
 assign(f,x);
}
static void restore(istringstream& in){
 ++visits;
 int l[6][6];
 string s[6],v;
 int id=0;
 for(int t=0;t<6;t++){
    in>>s[t];need(int(s[t].size())==m);
    for(int i=0;i<m;i++)if(s[t][i]=='1')l[t][i]=id++;
 }
 in>>v>>allowed;
 need(bool(in)&&allowed&&id==54/h&&int(v.size())==id);
 int k=0;
 for(int i=0;i<222;i++){
    int t=i%3+3*(i/111);
    w[i]=(i%37?s[t][orbit[i%37]]-'1':centers[t]);
    if(!w[i]){
       need(k<55);who[k]=i;var[i]=k;
       where0[k++]=i%37?l[t][orbit[i%37]]:-1;
    }
 }
 need(k==55);
 solve(v);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 cin>>h;need(h==6||h==9);m=36/h;
 for(int j=0,u=1;j<36;j++,u=2*u%37)orbit[u]=j%m;
 int n;
 for(int i=0;i<12;i++)cin>>n;
 cin>>n;need(0<n&&n<=64);
 for(int i=0;i<n;i++){
    Goal g;
    for(int& v:g)need(bool(cin>>v));
    target.push_back(g);
 }
 string line,tag;
 bool done=false;
 while(getline(cin,line)){
    if(line.empty())continue;
    istringstream in(line);in>>tag;
    if(tag=="lift")restore(in);
    if(tag=="compatible"){
       U a,b,c;in>>a>>b>>c;need(bool(in)&&c==visits);done=true;
    }
 }
 need(done);
 cout<<"trials "<<visits<<" "<<consistent<<" "<<attempts<<" "<<nonzero<<" "<<ordered<<" "<<exact<<"\n";
 cout<<"free";
 for(int j=0;j<56;j++)if(rankhist[j])cout<<" "<<j<<" "<<rankhist[j];
 cout<<endl;
}
