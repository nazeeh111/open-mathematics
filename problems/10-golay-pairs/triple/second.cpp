// Weighted radius enumeration using the array implementation in ternary/second.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <unordered_set>

namespace sweep {
using std::cerr;
using std::cout;
using std::array;
using std::vector;
using std::pair;
using std::uint64_t;
using Bits = std::uint32_t;
using Wide = std::int64_t;
using Tag = __uint128_t;
constexpr int points=17, distances=108, width=48, limit=100000000;
static_assert(points*(points-1)/2 < 2*distances);
using Answer=pair<vector<int>,vector<int>>;
std::set<Answer> answers;
uint64_t partial[points+1], total[points+1], trials[points+1], finals[points+1];
int doubles=0,triples=0;
int unbounded=0;
int target, max_entry=0, max_width=0;
int symmetry[16][8];

void guard(bool ok,int line) {
    if(!ok) throw std::runtime_error("arithmetic, dimension or coverage guard at "+std::to_string(line));
}
#define insist(expr) guard((expr),__LINE__)
inline int count(Bits m){return __builtin_popcount(m);}
inline int low(Bits m){return __builtin_ctz(m);}
inline Bits bit(int i){return Bits(1)<<i;}

// An age is twice the distance from a position to its nearer end.
// The final age is the span. The coordinates of each generator are
// nondecreasing. We store the table row by row, generators in columns.
struct Fan {
    int layers, size;
    int h[points][width];
    void push_unconstrained() {
        insist(size<width && layers+1<points);
        for(int i=0;i<=layers;i++) h[i][size]=0;
        for(int j=0;j<size;j++) h[layers+1][j]=h[layers][j];
        h[++layers][size++]=1;
    }
    void pop(){--layers;--size;}
    Bits support(int j) const {
        Bits r=0;
        for(int i=1;i<=layers;i++)if(h[i-1][j]<h[i][j])r|=bit(i);
        return r;
    }
    // Intersect with a single equality. A column with zero evaluation
    // survives. Opposite signs give a candidate column. A proper subset
    // of the positive increments witnesses that a column is not extreme.
    void slice(const Fan& f,const int diff[]) {
        layers=f.layers;size=0;
        Bits supp[width];
        int lo[width],hi[width],l=0,r=0;
        for(int j=0;j<f.size;j++) {
            if(diff[j]<0)lo[l++]=j;
            else if(diff[j]>0)hi[r++]=j;
            else{
                supp[size]=f.support(j);
                for(int i=0;i<=layers;i++)h[i][size]=f.h[i][j];
                ++size;
            }
        }
        insist(l>0 && r>0);
        for(int x=0;x<l;x++) for(int y=0;y<r;y++) {
            int a=lo[x],b=hi[y];
            Bits m=f.support(a)|f.support(b);
            bool reject=false;
            for(int j=0;j<size;j++)
                if((supp[j]&m)==supp[j] && supp[j]!=m){reject=true;break;}
            if(reject)continue;
            Wide old=0,g=0,c[points];
            for(int i=0;i<=layers;i++){
                c[i]=Wide(diff[b])*f.h[i][a]-Wide(diff[a])*f.h[i][b];
                insist(c[i]>=old);
                old=c[i];
                if(g!=1)g=std::gcd(g,old);
            }
            insist(g>0 && old/g<=limit);
            int v[points];
            for(int i=0;i<=layers;i++)v[i]=int(c[i]/g);
            for(int j=0;j<size;j++)if(supp[j]==m){
                int i=layers;
                while(i && h[i][j]==v[i])--i;
                if(!i){reject=true;break;}
            }
            if(reject)continue;
            for(int j=0;j<size;){
                if((supp[j]&m)==m && supp[j]!=m){
                    --size;supp[j]=supp[size];
                    for(int i=0;i<=layers;i++)h[i][j]=h[i][size];
                }else ++j;
            }
            insist(size<width);
            max_entry=std::max(max_entry,v[layers]);
            for(int i=0;i<=layers;i++)h[i][size]=v[i];
            supp[size++]=m;
        }
        max_width=std::max(max_width,size);
        Bits covered=0;
        for(int j=0;j<size;j++)covered|=supp[j];
        insist(covered==bit(layers+1)-2);
    }
};

// Each new radius carries one or more of four possible positions
// (two ends of each row). In the final layer use the left label at
// the centre. A sign bit always refers to an actual occupied site.
struct Layout {
    int n;
    int age[points],arm[points], value[points];
    int mark()const{return n;}
    void add(int i,Bits pattern){
        while(pattern) {
            insist(n<points);age[n]=i;arm[n++]=low(pattern);
            pattern&=pattern-1;
        }
    }
    void emit(const Fan& f,Bits x)const {
        if(f.size!=1){
            ++unbounded;
            cout<<"cone "<<n;
            for(int i=0;i<n;i++)
                cout<<" "<<arm[i]<<":"<<age[i]<<":"<<(x&bit(i)?-value[i]:value[i]);
            cout<<" rays";
            for(int j=0;j<f.size;j++){
                cout<<" /";for(int k=1;k<=f.layers;k++)cout<<" "<<f.h[k][j];
            }
            cout<<std::endl;return;
        }
        int h=f.h[f.layers][0],g=2*h;
        for(int k=0;k<n;k++)g=std::gcd(g,f.h[age[k]][0]);
        int width1=2*h/g+1;
        insist(0<width1&&width1<10000);
        Answer ans;
        ans.first.resize(width1);ans.second.resize(width1);
        for(int i=0;i<n;i++){
            int k=f.h[age[i]][0]/g;
            if(arm[i]&1)k=width1-1-k;
            int& a=(arm[i]&2?ans.second:ans.first)[k];
            insist(!a);a=x&bit(i)?-value[i]:value[i];
        }
        if(answers.insert(ans).second){
            cout<<"exact "<<n;
            for(auto v:{ans.first,ans.second}){
                cout<<" ";for(auto a:v)cout<<char('E'+a);
            }
            cout<<std::endl;
        }
    }
};

// All equality tests compare every generator. The hash is used only
// to choose which comparisons to make. At intermediate stages use
// the most recent age as a provisional span for cross-end distances.
// Changing the span adds the same value to all those distances.
struct Cluster {
    Bits parity;int first, length;
    bool fixed;
    int value[width];
};
std::unordered_set<std::string> complete;
struct Problem{
    Cluster groups[distances];
    int ng,ne;
    int link[distances];
    Bits endpoints[distances];int weight[distances];
    int odd[distances], no;
    void build(const Layout& w,const Fan& f,bool last) {
        int row[points][width];
        Bits hash[points];
        int hash_index[256];
        std::fill_n(hash_index,256,-1);
        Bits key[distances];
        auto D=f.h[f.layers];
        for(int i=0;i<w.n;i++) {
            Bits z=0;
            for(int j=0;j<f.size;j++){
                int u=f.h[w.age[i]][j];
                row[i][j]=(w.arm[i]&1)?2*D[j]-u:u;
                z+=Bits(row[i][j])*Bits(101+37*j+j*j);
            }
            hash[i]=z;
        }
        ng=ne=no=0;
        for(int b=1;b<w.n;b++) for(int a=0;a<b;a++){
            int side=w.arm[a]^w.arm[b];
            if(side>=2 || (!last && !side))continue;
            int i=(w.arm[a]&1)?a:b, k=a+b-i;
            // If a is on the right it is no nearer the centre than b.
            Bits h=hash[i]-hash[k];
            int l=int((h*0x9e3779b9u)>>24);
            while(hash_index[l]>=0){
                int t=hash_index[l];
                if(key[t]==h){
                    int j=0;
                    while(j<f.size && row[i][j]-row[k][j]==groups[t].value[j])++j;
                    if(j==f.size)break;
                }
                l=(l+1)&255;
            }
            if(hash_index[l]<0){
                insist(ng<distances);
                hash_index[l]=ng;key[ng]=h;
                auto& t=groups[ng++];
                t.first=-1;t.length=0;t.parity=0;
                bool forced=true;
                for(int j=0;j<f.size;j++){
                    int x=row[i][j]-row[k][j];
                    t.value[j]=x;
                    forced&=x>=D[j];
                }
                t.fixed=forced||last;
            }
            insist(ne<distances);
            auto& t=groups[hash_index[l]];
            endpoints[ne]=bit(a)|bit(b);
            weight[ne]=w.value[a]*w.value[b];if(weight[ne]%2)t.parity^=endpoints[ne];
            link[ne]=t.first;t.first=ne++;
            t.length+=weight[ne-1];
        }
        for(int i=ng-1;i>=0;--i)if(groups[i].length&1)odd[no++]=i;
    }

    bool touch(int x,int y,int dimension)const{
        const int *a=groups[x].value,*b=groups[y].value;
        int pos=0,neg=0;
        for(int j=0;j<dimension;j++){
            pos|=a[j]>b[j];
            neg|=a[j]<b[j];
        }
        return pos&&neg;
    }

    // Find a product of parity equations giving a contradiction.
    // Elimination proceeds from the smallest sign index.
    Tag reduce(Bits* echelon) const {
        Tag combination[points];
        for(int i=ng-1;i>=0;i--)if(groups[i].fixed){
            Bits m=groups[i].parity | (((groups[i].length>>1)&1)<<points);
            Tag a=Tag(1)<<i;
            while(m && m!=bit(points)){
                int j=low(m);
                if(echelon[j]){m^=echelon[j];a^=combination[j];}
                else{echelon[j]=m;combination[j]=a;break;}
            }
            if(m==bit(points))return a;
        }
        return 0;
    }
    bool repeated() const {
        // Within this one completed layout all further cuts are differences
        // between its edges. The partition therefore determines the section
        // of the initial cone, including its boundary.
        std::string partition(ne,' ');
        for(int i=0;i<ng;i++)
            for(int j=groups[i].first;j>=0;j=link[j])partition[j]=char(i);
        return !complete.insert(partition).second;
    }
    bool signs(const Bits* echelon,const Layout& w,const Fan& f) const {
        bool success=false;
        Bits free=0;
        for(int i=0;i<target;i++)if(!echelon[i])free|=bit(i);
        // Fix the last sign in each row. Every equation has even
        // parity in each row, so neither of these is a leading pivot.
        for(int row:{0,2}){
            int i=target-1;
            while((w.arm[i]&2)!=row)--i;
            insist(!echelon[i]);
            free&=~bit(i);
        }
        Bits u=0;
        do{
            Bits x=u|bit(points);
            for(int j=target-1;j>=0;--j)
                if(__builtin_parity(echelon[j]&x))x|=bit(j);
            bool found=true;
            for(int i=0;i<ng && found;i++){

                int s=0;
                for(int j=groups[i].first;j>=0;j=link[j])
                    s+=__builtin_parity(endpoints[j]&x)?-weight[j]:weight[j];
                found=s==0;
            }
            if(found){success=true;w.emit(f,x);}
            u=(u-free)&free;
        }while(u);
        return success;
    }
};

void append(Layout&,Fan&,Bits);
void impose(Layout& w,Fan& f,Bits stable,bool last){
    total[w.n]++;
    Problem t;
    t.build(w,f,last);
    int chosen=-1, best=t.no+1;
    int options[distances];
    // An odd group that must be settled now needs another odd group.
    for(int i=0;i<t.no;i++){
        auto a=t.odd[i];
        if(!t.groups[a].fixed)continue;
        int num=0,candidates[distances];
        for(int j=0;j<t.no && num<best;j++){
            int b=t.odd[j];
            if(i!=j && t.touch(a,b,f.size))candidates[num++]=b;
        }
        if(num==0)return;
        if(num<best){best=num;chosen=a;std::copy_n(candidates,num,options);}
    }
    auto branch=[&](int a,int b){
        Fan g;
        int diff[width];
        for(int j=0;j<f.size;j++)diff[j]=t.groups[a].value[j]-t.groups[b].value[j];
        g.slice(f,diff);
        impose(w,g,stable,last);
    };
    if(chosen>=0){
        for(int i=0;i<best;i++)branch(chosen,options[i]);
        return;
    }
    Bits piv[points]={};
    auto witness=t.reduce(piv);
    if(!witness){
        if(!last){append(w,f,stable);return;}
        if(f.size>1 && t.repeated())return;
        ++trials[w.n];
        if(t.signs(piv,w,f)){
            ++finals[w.n];
            if(f.size==1)return;
        }
    }
    // An inconsistent sum of equations can be repaired only by
    // merging a group inside the witness with one outside it.
    // For an exact (nonlinear) failure allow any further merger.
    for(int i=t.ng-1;i>=0;i--)for(int j=0;j<i;j++)
        if((!witness||(((witness>>i)^(witness>>j))&1)) && t.touch(i,j,f.size))
            branch(i,j);
}

void weights(Layout& w,Fan& f,Bits stable,bool last,int start){
    int a=doubles,b=triples;
    for(int i=0;i<start;i++){a-=int(w.value[i]==2);b-=int(w.value[i]==3);}
    int size=w.n-start;
    for(Bits both=0;both<bit(size);both++){
        int take=count(both);
        if(take>a+b||a+b-take>target-w.n)continue;
        for(Bits th=both;;th=(th-1)&both){
            if(count(th)<=b&&take-count(th)<=a){
                for(int i=0;i<size;i++)w.value[start+i]=1+!!(both&bit(i))+!!(th&bit(i));
                if(!start){
                    if(w.value[0]*w.value[1]==w.value[2]*w.value[3])append(w,f,stable);
                }else{
                    if(last)complete.clear();
                    impose(w,f,stable,last);
                }
            }
            if(!th)break;
        }
    }
}
void append(Layout& w,Fan& f,Bits stable){
    int n=w.mark();
    partial[n]++;
    int left=target-n;
    f.push_unconstrained();
    if(left<=2) {
        // Centre of either row. The age itself is still a variable
        // when the centre is empty, since the span is not known.
        for(int m:{5,4,1,0})if(count(m)==left){

            if(!complete.empty())complete.clear();
            w.add(f.layers,m);weights(w,f,stable,true,n);w.n=n;
        }
    }
    for(int m=15;m;m--){
        int k=count(m);
        if(k>left)continue;
        // One representative per orbit of ordered radius patterns.
        // This version uses the lexicographically largest representative.
        Bits next=0;
        for(Bits u=stable;u;u&=u-1){
            int j=low(u);
            if(symmetry[m][j]>m){next=0;break;}
            if(symmetry[m][j]==m)next|=bit(j);
        }
        if(!next)continue;
        w.add(f.layers,m);weights(w,f,next,false,n);w.n=n;
    }
    f.pop();
}

void run(){
    for(int m=0;m<16;m++)for(int j=0;j<8;j++)
        for(int i=0;i<4;i++)if(m&bit(i)){
            int row=(i/2)^(j&1),end=(i%2)^((j>>(row+1))&1);
            symmetry[m][j]|=bit(2*row+end);
        }
    Layout w;
    w.n=0;w.add(0,15);
    Fan f;
    f.layers=0;f.size=0;
    weights(w,f,255,false,0);
    for(int i=4;i<=target;i++)cout<<"level "<<i<<' '<<partial[i]<<' '<<total[i]
        <<' '<<trials[i]<<' '<<finals[i]<<'\n';
    cout<<"done "<<target<<" records "<<answers.size()<<" cones "<<unbounded<<" maximum "<<max_entry<<' '<<max_width<<std::endl;
}
}
int main(int argc,char** argv){
    using namespace sweep;
    if(argc!=4)return 2;
    target=std::stoi(argv[1]);doubles=std::stoi(argv[2]);triples=std::stoi(argv[3]);
    insist(target>=4 && target<=points && doubles>=0 && triples>=0);
    int p=target+3*doubles+8*triples;
    insist(p==5||p==13||p==17);
    run();
    return !cout.flush();
}
