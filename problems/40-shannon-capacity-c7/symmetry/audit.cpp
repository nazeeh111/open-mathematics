// Independent finite check. Work directly with binary subset sums.
// Build with a C++20 compiler. No data files or command line arguments.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

void require(bool ok) { if (!ok) throw runtime_error("failed finite check"); }

int add(int u,int v,int m=1) {
    int r=0;
    for(int w=1;u||v;w*=7,u/=7,v/=7) r+=w*((u%7+m*(v%7)+49)%7);
    return r;
}
int dot(int u,int v) {
    int r=0;
    for(;u&&v;u/=7,v/=7) r+=(u%7)*(v%7);
    return r%7;
}
int mul(int u,int m) {return add(0,u,m);}
int line(int v) {
    int r=v;
    for(int m=2;m<=6;m++) r=min(r,mul(v,m));
    return r;
}
vector<int> lines(int size) {
    vector<int> p;
    for(int i=1;i<size;i++) if(i==line(i)) p.push_back(i);
    return p;
}
struct Image { int t=0,u=0,v=0; };
template<int M>
vector<Image> subsets() {
    // Choose among the three actual letters of each orbit.
    vector<Image> ans(1);
    int w=1;
    for(int j=0;j<M;j++,w*=7){
        int a=1,b=1;
        for(int k=0;k<3;k++){
            int old=ans.size();
            for(int i=0;i<old;i++) {
                auto [t,u,v]=ans[i];
                ans.push_back({t+w,add(u,a*w),add(v,b*w)});
            }
            a=a*2%7; b=b*4%7;
        }
    }
    require(ans.size()==(1u<<(3*M)));
    return ans;
}

using Block=bitset<343>;
Block blocked[343];
int sum3[343][343];
// Add one more fixed column to a binary subset-sum set S in the
// three-dimensional centroid space. The new translate must avoid all
// differences already realized by equal residual images.
void extend(const vector<int>& eligible,const vector<int>& S,int level){
    require(level<4);
    for(int i=0;i<int(eligible.size());i++){
        int g=eligible[i];
        vector<int> T=S;
        for(int x:S)T.push_back(sum3[x][g]);
        Block nope;
        for(int x:T)for(int y:T)nope|=blocked[add(x,y,-1)];
        vector<int> next;
        for(int j=i+1;j<int(eligible.size());j++)
            if(!nope[eligible[j]])next.push_back(eligible[j]);
        extend(next,T,level+1);
    }
}
void singular(const string& R) {
    for(int v:lines(343)){
        bool ok=true;
        for(int k=1;k<=6;k++) if(R[mul(v,k)])ok=false;
        if(!ok)continue;
        vector<int> allowed;
        for(int x=0;x<343;x++){
            bool good=true;
            for(int k=0;k<7;k++) if(R[add(x,v,k)])good=false;
            if(good)allowed.push_back(x);
        }
        for(int a:allowed)for(int b:allowed)
            require(!binary_search(allowed.begin(),allowed.end(),add(a,b,-1)));
    }
}
void three(){
    auto data=subsets<3>();
    auto forms=lines(343);
    require(forms.size()==57);
    set<string> all;
    map<int,int> survivors;
    for(int u:forms)for(int v:forms){
        array<vector<int>,49> bucket;
        string R(343,0);
        bool collision=false;
        for(auto x:data){
            int z=dot(u,x.u)+7*dot(v,x.v);
            for(int y:bucket[z]){
                if(x.t==y){collision=true;break;}
                R[add(x.t,y,-1)]=1;
                R[add(y,x.t,-1)]=1;
            }
            if(collision)break;
            bucket[z].push_back(x.t);
        }
        if(collision)continue;
        R[0]=1;
        survivors[count(R.begin(),R.end(),char(1))]++;
        all.insert(R);
    }
    require(!survivors.empty());
    for(int i=0;i<343;i++)for(int j=0;j<343;j++)sum3[i][j]=add(i,j);
    for(auto& R:all){
        require(count(R.begin(),R.end(),char(1))==127 || count(R.begin(),R.end(),char(1))==135);
        singular(R);
        vector<int> good;
        for(int i=0;i<343;i++){
            if(!R[i]&&i<mul(i,-1))good.push_back(i);
            blocked[i].reset();
            for(int j=0;j<343;j++)if(R[sum3[i][j]])blocked[i].set(j);
        }
        extend(good,{0},0);
    }
    cout<<"PASS three triples, 3249 ordered pairs of forms, "<<all.size()<<" distinct residual difference sets"<<endl;
    for(auto [i,j]:survivors)cout<<"  size "<<i<<" occurs "<<j<<" times"<<endl;
}
using Bits=bitset<400>;
Bits eliminated[2401];
uint16_t differences[2401][2401];
// Two independent row forms determine the rank-two map. Identify their
// span by its two least line representatives. This does not use echelon form.
vector<pair<int,int>> spans(const vector<int>& forms) {
    vector<pair<int,int>> result;
    for(int i:forms)for(int j:forms)if(i<j){
        bool first=true;
        for(int t=1;t<=6;t++)if(line(add(i,j,t))<j)first=false;
        if(first)result.emplace_back(i,j);
    }
    return result;
}
bool dissociated(const vector<int>& cols){
    vector<int> S(1,0);
    for(int g:cols){
        int m=S.size();
        for(int i=0;i<m;i++) S.push_back(add(S[i],g));
    }
    sort(S.begin(),S.end());
    return adjacent_find(S.begin(),S.end())==S.end();
}
using Center=array<int,4>;
vector<Center> centroids(){
    vector<int> vals;
    for(int i=1;i<49;i++)if(i<mul(i,-1))vals.push_back(i);
    vector<Center> out;
    for(int x:vals)for(int y:vals)for(int z:vals)
        if(x<y&&y<z&&dissociated({1,7,x,y,z}))out.push_back({7,x,y,z});
    return out;
}
void four(){
    auto data=subsets<4>();
    auto normals=lines(2401);
    auto ranges=spans(normals);
    auto systems=centroids();
    require(normals.size()==400&&ranges.size()==2850&&systems.size()==40);
    for(int x=0;x<2401;x++){
        for(int i=0;i<400;i++)if(!dot(x,normals[i]))eliminated[x].set(i);
        for(int y=0;y<2401;y++)differences[x][y]=add(x,y,-1);
    }
    // Append the fixed column. Work with 3 times the actual fixed part
    // of the image, so the four triple coefficients are the centroids.
    vector<array<uint8_t,8192>> base(systems.size());
    for(int d=0;d<int(systems.size());d++)for(int i=0;i<4096;i++){
        int t=data[i].t,z=0;
        for(int g:systems[d]){
            z=add(z,g,t%7);
            t/=7;
        }
        base[d][i]=z;
        base[d][i+4096]=add(z,3);
    }
    long long eliminated_total=0;
    for(auto [b1,b2]:ranges){
        array<uint16_t,4096> residue;
        for(int i=0;i<4096;i++)residue[i]=49*(dot(b1,data[i].u)+7*dot(b2,data[i].u));
        for(auto& values:base){
            int heads[2401]{},next[8193];
            Bits bad;
            for(int j=1;j<=8192&&!bad.all();++j){
                int h=(j-1)&4095;
                int address=values[j-1]+residue[h];
                for(int p=heads[address];p;p=next[p]){
                    int diff=differences[data[h].v][data[(p-1)&4095].v];
                    bad|=eliminated[diff];
                }
                next[j]=heads[address];heads[address]=j;
            }
            require(bad.all());
            eliminated_total+=bad.count();
        }
    }
    require(eliminated_total==45600000);
    cout<<"PASS four triples, "<<eliminated_total<<" systems eliminated by binary collisions"<<endl;
}
int main(){
    require(dissociated({1,7,1+2*7,1+4*7,3+7}));
    require(dissociated({1,2}));
    three();four();
}
