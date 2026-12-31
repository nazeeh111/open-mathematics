// Independent cap-turns thresholds via colors and monochromatic components.
// C++17. No pairing table or path-state graph is read.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using Bits=uint64_t;
using Labels=vector<int>;
int pop(Bits n){return __builtin_popcountll(n);}
int yes(int m,int i){return (m>>i)&1;}

// State for a k-site boundary. Vertices of the same connected color
// component have equal labels, numbered in order of first occurrence.
// Complementing all colors is immaterial.
struct State{Labels name,shade;};
vector<State> states[7];
map<Labels,Bits> indexer[7];
void alphabet(int k,Labels &l,int classes){
    if(int(l.size())<k){
        for(int t=0;t<=classes;t++){
            l.push_back(t);
            alphabet(k,l,max(classes,t+1));
            l.pop_back();
        }
        return;
    }
    if(classes<2)return;
    int transitions=0;
    Labels shade(k,0);
    for(int i=0;i<k;i++){
        transitions+=l[i]!=l[(i+1)%k];
        if(i+1<k)shade[i+1]=transitions%2;
    }
    if(transitions!=2*(classes-1))return;
    for(int i=0;i<k;i++)for(int j=0;j<i;j++)
        if(l[i]==l[j]&&shade[i]!=shade[j])return;
    // Exclude crossing labels.
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)
    for(int c=b+1;c<k;c++)for(int d=c+1;d<k;d++)
        if(l[a]==l[c]&&l[b]==l[d]&&l[a]!=l[b])return;
    assert(states[k].size()<63);
    indexer[k][l]=Bits(1)<<states[k].size();
    states[k].push_back({l,shade});
}

struct Union {
    int f[10];
    Union(){iota(f,f+10,0);}
    int root(int a){return f[a]==a?a:f[a]=root(f[a]);}
    void add(int x,int y){f[root(x)]=root(y);}
    Bits project(int k,int size){
        int cls[10];fill(cls,cls+10,-1);
        int next=0;
        Labels word(k);
        for(int i=0;i<k;i++){
            auto &s=cls[root(i)];
            if(s<0)s=next++;
            word[i]=s;
        }
        for(int i=k;i<size;i++)if(cls[root(i)]<0)return 0;
        if(next==1)return 0;
        return indexer[k].at(word);
    }
};
// One leaf with no split, or two triangles sharing a new diagonal.
// Test all assignments directly on the triangles' three corners.
Bits base(int mask){
    if(pop(mask)>1)return 0;
    const int k=3+pop(mask);
    vector<array<int,3>> faces;
    if(k==3)faces.push_back({0,1,2});
    else{
        int i=__builtin_ctz(mask);
        faces.push_back({i,i+1,(i+3)%4});
        faces.push_back({i+1,(i+2)%4,(i+3)%4});
    }
    Bits out=0;
    for(int col=0;col<(1<<k);col++){
        Union u;
        bool okay=true;
        for(auto t:faces){
            int n=0;
            for(int i:t) n+=yes(col,i);
            if(n==0||n==3){okay=false;break;}
            for(int i:t)for(int j:t)if(yes(col,i)==yes(col,j))u.add(i,j);
        }
        if(okay)out|=u.project(k,k);
    }
    assert(pop(out)==(k==3?3:5));
    return out;
}

struct Rule{
    int parent,child[3];
    struct Row{Bits a,b,c,d;};
    vector<Row> table;
    Rule(int m,int spokes):parent(m){
        int v[3],mid[3],h[3],n=0;
        fill(mid,mid+3,-1);fill(h,h+3,-1);
        for(int i=0;i<3;i++){
            v[i]=n++;
            if(yes(m,i))mid[i]=n++;
        }
        const int center=n++;
        for(int i=0;i<3;i++)if(yes(spokes,i))h[i]=n++;
        Labels map[3];
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            for(int x:{v[i],mid[i],v[j],h[j],center,h[i]})
                if(x>=0)map[i].push_back(x);
            child[i]=(mid[i]>=0)+2*(h[j]>=0)+4*(h[i]>=0);
            assert(map[i].size()==size_t(3+pop(child[i])));
        }
        // Recursively unify the vertex classes of same-color components.
        // All three children use a common center, fixed at shade zero.
        Bits path[3];
        auto extend=[&](auto self,int r,array<int,10> col,Union u)->void{
            if(r==3){
                Bits q=u.project(center,n);
                if(q)table.push_back({path[0],path[1],path[2],q});
                return;
            }
            auto &M=map[r];
            int k=M.size();
            int w=find(M.begin(),M.end(),center)-M.begin();
            int z=-1;
            for(auto &s:states[k]){
                z++;
                auto shade=col;
                bool fail=false;
                for(int i=0;i<k;i++){
                    int tone=s.shade[i]^s.shade[w],a=M[i];
                    if(shade[a]>=0&&shade[a]!=tone){fail=true;break;}
                    shade[a]=tone;
                }
                if(fail)continue;
                Union t=u;
                for(int i=0;i<k;i++)for(int j=0;j<i;j++)
                    if(s.name[i]==s.name[j])t.add(M[i],M[j]);
                path[r]=Bits(1)<<z;
                self(self,r+1,shade,t);
            }
        };
        array<int,10> blank;blank.fill(-1);
        extend(extend,0,blank,Union{});
    }
    Bits output(Bits a,Bits b,Bits c)const{
        Bits d=0;
        for(auto &t:table)if((a&t.a)&&(b&t.b)&&(c&t.c))d|=t.d;
        return d;
    }
};
struct Entry{int cost;Bits profile;bool fresh;};
using Frontier=vector<Entry>;
bool offer(Frontier &L,int cost,Bits x){
    for(auto &y:L)if(y.cost<=cost&&(x&y.profile)==y.profile)return false;
    L.erase(remove_if(L.begin(),L.end(),[&](auto &y){
        return cost<=y.cost && (x&y.profile)==x;
    }),L.end());
    L.push_back({cost,x,true});
    return true;
}

void closure(vector<Rule> const &rules,bool faces){
    int limit=faces?45:14;
    array<Frontier,8>K;
    for(int m=0;m<8;m++)if(pop(m)<=1)offer(K[m],int(faces)+pop(m),base(m));
    // Saturate by height, computing only triples with a newly reached
    // state. Lower cost and subset of options is the dominance rule.
    long long checked=0;
    for(int round=1;;round++){
        auto next=K;
        for(auto &L:next)for(auto &y:L)y.fresh=false;
        for(auto &r:rules){
            auto &A=K[r.child[0]],&B=K[r.child[1]],&C=K[r.child[2]];
            for(auto a:A)for(auto b:B){
                if(a.cost+b.cost>limit)break;
                for(auto c:C){
                    int cost=a.cost+b.cost+c.cost;
                    if(cost>limit)break;
                    if(!a.fresh&&!b.fresh&&!c.fresh)continue;
                    checked++;
                    offer(next[r.parent],cost,r.output(a.profile,b.profile,c.profile));
                }
            }
        }
        int fresh=0,total=0;
        for(auto &L:next){
            sort(L.begin(),L.end(),[](auto &a,auto &b){return a.cost<b.cost;});
            for(auto y:L){fresh+=y.fresh;total++;}
        }
        K=std::move(next);
        cout<<"height "<<round<<" retained "<<total<<" fresh "<<fresh<<" combinations "<<checked<<endl;
        if(!fresh)break;
        assert(round<100);
    }
    vector<int> low(3,limit+1);
    for(auto x:K[0])for(int i=pop(x.profile);i<3;i++)low[i]=min(low[i],x.cost);
    reverse(low.begin(),low.end());
    cout<<(faces?"triangles":"split incidences")<<" minima";
    for(int w:low)cout<<" "<<w;
    cout<<endl;
    assert(low==(faces?vector<int>{19,27,45}:vector<int>{6,8,14}));
}
int main(){
    for(int k:{3,4,5,6}){
        Labels l;
        alphabet(k,l,0);
        cout<<"boundary "<<k<<" color partitions "<<states[k].size()<<endl;
    }
    vector<Rule> rules;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)rules.emplace_back(i,j);
    closure(rules,true);
    closure(rules,false);
}
