// Search for six-port decompositions with an odd path disjoint from the
// other two. The odd path is allowed to depend on the other pairing.
#include <array>
#include <algorithm>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <stdexcept>
#include <vector>
using namespace std;
using B=uint32_t;
B b(int j){return B(1)<<j;}
int first(B x){return __builtin_ctz(x);}
void test(bool ok){if(!ok)throw runtime_error("long path finder");}
using VI=vector<int>;
struct G{
 int n,m=0,slot[6]{},u[26]{},v[26]{};
 B edge[14]{},adj[14]{},all,term=0;
 string key,walk[16];
 int answer,x,y;
 array<string,2> result[3];
 VI four;
 G(const string& g):n(g[0]-63),key(g){
    test((n==12 || n==13) && g.size()==1+(n*(n-1)/2+5)/6);
    int j=0;
    for(int i=1;i<n;i++)for(int z=0;z<i;z++,j++)if((g[1+j/6]-63)&(32>>(j%6))){
        test(m<26);
        u[m]=z;v[m]=i;edge[z]|=b(m);edge[i]|=b(m);
        adj[z]|=b(i);adj[i]|=b(z);m++;
    }
    test(m==2*n-3);all=b(m)-1;
    int k=0;
    for(int i=0;i<n;i++)if(__builtin_popcount(edge[i])==3){test(k<6);term|=b(i);slot[k++]=i;}
    test(k==6);
 }
 int other(int a,int j){return a^u[j]^v[j];}
 char letter(int x){return char('a'+x);}
 // Return paths in a residual cycle partition.
 bool cycles(B free,int level){
    if(!free){answer=level;return true;}
    int i=first(free);
    walk[level]=string(1,letter(u[i]));
    return back(free^b(i),level,v[i],u[i],b(u[i]));
 }
 bool back(B free,int level,int a,int goal,B seen){
    if(a==goal)return !(walk[level].size()%2)&&cycles(free,level+1);
    if(seen&b(a))return false;
    walk[level]+=letter(a);
    for(B f=free&edge[a];f;f&=f-1)
        if(back(free^(f&-f),level,other(a,first(f)),goal,seen|b(a)))return true;
    walk[level].pop_back();return false;
 }
 // Try the two other paths in order, then the cycles.
 int opp[2],target[2],row;
 B reserved=0;
 bool extend(B free,int step,int w,B seen,int parity){
    if(seen&b(w))return false;
    walk[step]+=letter(w);
    if(w==target[step-1]){
        if(step==1){
            int p=int(walk[step].size()+1)&1;
            if(result[row][p].empty() && extend(free,2,opp[1],reserved,p)){
                walk[step].pop_back();return true;
            }
        }else if(cycles(free,3)){
            string s;
            for(int j=0;j<answer;j++){if(j)s+=',';s+=walk[j];}
            result[row][parity]=s;
            walk[step].pop_back();
            return true;
        }
    }else{
        for(B f=free&edge[w];f;f&=f-1)
            if(extend(free^(f&-f),step,other(w,first(f)),seen|b(w),parity)){
                walk[step].pop_back();return true;
            }
    }
    walk[step].pop_back();return false;
 }
 bool capable(int p)const{
    for(int k=0;k<3;k++)if(result[k][(p>>k)&1].empty())return false;
    return true;
 }
 void offer(B free,B avoid){
    reserved=avoid;
    for(row=0;row<3;row++){
        opp[0]=slot[four[0]];target[0]=slot[four[row+1]];
        VI rest;
        for(int i=1;i<4;i++)if(i!=row+1)rest.push_back(slot[four[i]]);
        opp[1]=rest[0];target[1]=rest[1];
        while((result[row][0].empty()||result[row][1].empty()) &&
                extend(free,1,opp[0],reserved,0)){}
    }
 }
 void fixed(int k,int a,B free,B seen){
    if(a==slot[y]){
        if(!k)offer(free,seen|b(a));
        return;
    }
    if(!k)return;
    for(B f=free&edge[a];f;f&=f-1){
        int z=other(a,first(f));
        if((seen&b(z)) || ((term&b(z))&&z!=slot[y]))continue;
        walk[0]+=letter(z);
        fixed(k-1,z,free^(f&-f),seen|b(z));
        walk[0].pop_back();
    }
 }
 bool assigned(int i,int j,int p)const{
    if(x==i||x==j||y==i||y==j)return true;
    int bits=0;
    for(int k=1;k<=3;k++)if((p>>(k-1))&1)bits|=1<<four[k];
    return ((bits>>i)&1)==((bits>>j)&1);
 }
 void work(){
    // Slot -1 is the ordinary case. Other requirements at order
    // twelve specify a repeated pair of nonadjacent terminals.
    VI demands{-1};
    if(n==12)for(int i=0;i<6;i++)for(int j=0;j<i;j++)
        if(!(adj[slot[i]]&b(slot[j])))demands.push_back(6*i+j);
    cout<<key;
    for(int length=1;length<=n-5 && !demands.empty();length+=2)
    for(x=0;x<6 && !demands.empty();x++)for(y=x+1;y<6 && !demands.empty();y++){
        if(length==1 && !(adj[slot[x]]&b(slot[y])))continue;
        four.clear();
        for(int j=0;j<6;j++)if(j!=x&&j!=y)four.push_back(j);
        for(auto& r:result)r={};
        walk[0]=string(1,letter(slot[x]));
        for(int k=1;k<=length;k+=2)fixed(k,slot[x],all,b(slot[x]));
        for(int p:{0,3,5,6})if(capable(p)){
            VI left;
            for(int d:demands)if(d>=0&&((d/6==y&&d%6==x)||!assigned(d/6,d%6,p)))left.push_back(d);
            if(left.size()!=demands.size()){
                cout<<' '<<x<<y<<p;
                for(int k=0;k<3;k++)cout<<' '<<result[k][(p>>k)&1];
                demands=left;
            }
        }
    }
    for(int d:demands)cerr<<"UNMET "<<key<<" "<<d<<endl;
    cout<<'\n';
 }
};
int main()try{
    string t;
    while(getline(cin,t)){
        G g(t);g.work();
    }
    cout.flush();test(cin.eof()&&cout);
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
