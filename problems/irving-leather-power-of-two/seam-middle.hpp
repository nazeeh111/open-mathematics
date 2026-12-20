// The four- and five-active cases. Include after the forward tables
// and final_budgets() in seam-blocks.cpp.
#include <map>
namespace partial::middle {
using Score=std::int64_t;
constexpr Score goal=190110;
using Row=array<Byte,60>;
using Fine=array<array<int,16>,15>;
struct Group {
    vector<pair<int,int>> original;
    set<Fine> witnesses;
};
using Index=map<Row,map<Row,Group>>;

int upper(const Vertex&n,const Values&v,int m){
    int u=v.u[member[n.code][m]];
    assert(m<255 && u<=96);
    return u;
}
Byte byte_value(int x){
    assert(0<=x&&x<=96);
    return Byte(x);
}
int sq_weight(int t,int d){return t==4 && d==2 ? 1 : 2;}

struct Test {
    const int t,r,pairs,lo,hi,R,budget;
    Index groups;
    vector<Row> front,perms;
    vector<array<int,16>> idle;
    map<Row,Score> cheap;
    int a_count=0,g_count=0,split=0;
    Score actives=0,refinements=0,checked=0;
    Score peak=0;
    Test(int d,int a,int b):t(d),r(8-t),pairs(t*(t-1)/2),
        lo(a),hi(b),R(56-lo),budget(min(56,R+7*t)){
        assert((t==4||t==5)&&0<=lo&&lo<=hi&&hi<=56-r);
        // Masks of equal size are always listed in decreasing order.
        int rank[32]={},n[3]={};
        for(int h=(1<<t)-1;h>0;h--)if(card(h)<=2)rank[h]=n[card(h)]++;
        int x[5]={0,1,2,3,4};
        do{
            Row arow{};
            for(int h=(1<<t)-1;h>0;h--)if(card(h)<=2){
                int e=card(h),g=0;
                for(int i=0;i<t;i++)if(h&(1<<i))g+=1<<x[i];
                for(int j=0;j<=r;j++)arow[index(e,j,rank[h])]=index(e,j,rank[g]);
            }
            perms.push_back(arow);
        }while(next_permutation(x,x+t));
        do{
            array<int,16> c{};
            for(int j=1;j<(1<<r);j++)
                c[j]=c[j&(j-1)]|(1<<x[__builtin_ctz(j)]);
            idle.push_back(c);
        }while(next_permutation(x,x+r));
        assert(int(perms.size()*idle.size())==(t==4?576:720));
    }
    int length(int d)const{return d==1?t:pairs;}
    int index(int d,int j,int i)const{
        return (d==1?0:t*(r+1))+j*length(d)+i;
    }
    int row(int d,int i)const{return d==1?i:t+i;}
    Row descending(Row p)const{
        for(int d:{1,2})for(int j=0;j<=r;j++){
            auto a=p.begin()+index(d,j,0);
            sort(a,a+length(d),greater<Byte>());
        }
        return p;
    }
    // Compare the complete, zero-padded lists. The first pass uses
    // sorted columns, independently for every idle cardinality.
    static bool below(const Row&a,const Row&b){
        for(int i=0;i<60;i++)if(a[i]>b[i])return false;
        return true;
    }
    void insert(const Row&a){
        for(auto&b:front)if(below(a,b))return;
        for(int i=int(front.size())-1;i>=0;i--)if(below(front[i],a)){
            front[i]=front.back();front.pop_back();
        }
        front.push_back(a);
    }
    Score score(const Row&p,const Row&f)const{
        Score total=0;
        for(int d:{1,2})for(int i=0;i<length(d);i++){
            Score z=0;
            for(int j=0;j<=r;j++){
                int a=index(d,j,i);
                z+=int(p[a])*f[a];
            }
            total+=sq_weight(t,d)*z*z;
        }
        return total;
    }
    // A is the earlier side after removing the central history.
    void earlier(int id,const Vertex&n,const Values&v,int mask){
        int I=255-mask;
        if(n.raw.u[I]>1)return; // nonempty filter supported on idle lines
        int count[256]={},required=0,touched=0;
        for(int j=2;j<int(n.key.size());j+=3){
            int m=Byte(n.key[j]),d=card(m&mask);
            count[m]=Byte(n.key[j+1]);
            touched|=m&I;
            required=max(required,int(Byte(n.key[j+2]))-d*(card(m)-1));
        }
        if(R<max(required,card(touched)))return;
        Row p{};
        int k[3]={};
        for(int h=mask;h;h=(h-1)&mask)if(card(h)<=2){
            int d=card(h),i=k[d]++;
            int a[5]={};
            for(int u=h+I;;u=(u-1)&(h+I)){
                a[card(u&I)]+=count[u];
                if(!u)break;
            }
            // The only unknown term below r is j=3 for r=4,d=2.
            // A filter using j idle positions occurs in 4-j deletions.
            if(d==2&&r==4){
                int b=0;
                for(int j=I;j;j&=j-1)b+=upper(n,v,h+I-(j&-j));
                for(int j=0;j<=2;j++)b-=(4-j)*a[j];
                a[3]=max(b,a[3]);
            }
            int J=upper(n,v,h+I);
            if(R+d<=4)J=accumulate(a,a+R+1,0);
            J=min(J,bound6[min(30,R+d*(d+r-1))]);
            for(int j=0,L=0;j<=r;j++){
                L+=a[j];
                p[index(d,j,i)]=byte_value(j==r?J:min(J,L));
            }
        }
        auto label=descending(p);
        auto&block=groups[label];
        if(block.empty())insert(label);
        block[p].original.emplace_back(id,mask);
        ++a_count;
    }
    // Final check with both bijections fixed. For each active set h
    // keep a baseline for the full idle set, and for every proper
    // idle subset its exact-support envelope or the excess above
    // the baseline. In the former case all smaller terms are exact.
    Fine detail(const Vertex&n,const Values&v,int mask,bool left,const Row&p)const{
        Fine m{};
        int I=255-mask,k[3]={};
        for(int h=mask;h;h=(h-1)&mask)if(card(h)<=2){
            int d=card(h),a=k[d]++,i=row(d,a),pos=(1<<r)-1;
            int b=left?p[index(d,r,a)]:upper(n,v,255-h-I);
            for(int u=I;;u=(u-1)&I){
                int z;
                if(u==I)z=b;
                else if(!left)z=max(0,upper(n,v,255-h-u)-b);
                else{
                    z=upper(n,v,h+u);
                    if(u)for(int w=(u-1)&u;;w=(w-1)&u){
                        assert(card(h+w)<=4);
                        int e=n.raw.u[h+w];
                        z+=(card(w)^card(u))&1?-e:e;
                        if(!w)break;
                    }
                    z=max(z,0);
                }
                m[i][pos--]=z;
                if(!u)break;
            }
        }
        return m;
    }
    void compare_fine(const Fine&a,const Fine&b,const Row&perm,Score base){
        int permrow[15]={};
        for(int d:{1,2})for(int i=0;i<length(d);i++)
            permrow[row(d,i)]=row(d,perm[index(d,0,i)]-index(d,0,0));
        for(auto&M:idle){
            Score z=base;
            for(int i=0;i<t+pairs;i++){
                Score u=0;
                for(int j=0;j<(1<<r);j++)
                    u+=a[permrow[i]][M[j]]*b[i][j];
                z+=u*u*sq_weight(t,i<t?1:2);
            }
            ++checked;
            peak=max(peak,z);
        }
    }

    void later(const Vertex&n,const Values&v,int mask){
        int I=255-mask;
        Row f{};
        int k[3]={};
        for(int h=mask;h;h=(h-1)&mask)if(card(h)<=2){
            int d=card(h),i=k[d]++,a[6]={};
            for(int u=I;;u=(u-1)&I){
                a[card(u)]=max(a[card(u)],upper(n,v,255-h-u));
                if(!u)break;
            }
            for(int j=r;j>=0;j--){
                a[j]=max(a[j],a[j+1]);
                f[index(d,j,i)]=byte_value(a[j]-a[j+1]);
            }
        }
        ++g_count;
        Score base=2*square(v.u[255]);
        auto label=descending(f);
        auto [it,fresh]=cheap.try_emplace(label,0);
        if(fresh)for(auto&p:front)it->second=max(it->second,score(p,label));
        if(base+it->second<=goal){
            peak=max(peak,base+it->second);
            return;
        }
        // Revisit all groups, including those dominated on sorted lists.
        // Try all common relabelings of the active subset rows.
        ++split;
        auto right=detail(n,v,mask,false,f);
        for(auto&[sig,block]:groups){
            Score coarse=base+score(sig,label);
            if(coarse<=goal){
                peak=max(peak,coarse);
                continue;
            }
            for(auto&[p,group]:block)for(auto&perm:perms){
                ++actives;
                Row q{};
                for(int i=0;i<60;i++)q[i]=p[perm[i]];
                Score e=base+score(q,f);
                if(e<=goal){
                    peak=max(peak,e);
                    continue;
                }
                ++refinements;
                if(group.witnesses.empty())for(auto [id,m]:group.original)
                    group.witnesses.insert(detail(graph[id],vector_at(id,budget),m,true,p));
                assert(!group.witnesses.empty());
                for(auto&a:group.witnesses)compare_fine(a,right,perm,base);
            }
        }
    }
    Score run(){
        for(int i=0;i<int(graph.size());i++){
            const auto&n=graph[i];if(n.birth>budget)continue;
            auto v=vector_at(i,budget);
            for(int m=1;m<255;m++)if(card(m)==t&&representative(n.code,m))
                earlier(i,n,v,m);
        }
        printf("early %d %d %d %d %zu %zu\n",t,lo,hi,a_count,groups.size(),front.size());
        fflush(stdout);
        assert(!front.empty());
        for(int i=0;i<int(graph.size());i++){
            const auto&n=graph[i];if(n.birth>hi)continue;
            auto v=vector_at(i,hi);
            for(int m=1;m<255;m++)if(card(m)==t&&representative(n.code,m))
                later(n,v,m);
        }
        assert(g_count>0);
        printf("late %d %d %d %d %zu %d %lld %lld %lld %lld\n",t,lo,hi,
            g_count,cheap.size(),split,(long long)actives,(long long)refinements,
            (long long)checked,(long long)peak);
        fflush(stdout);
        return peak;
    }
};

// Interval bounds use the upper end for the later budget and the
// lower end for the earlier budget. A failed interval proves nothing.
// Repeat on both subintervals, down to a single cost if necessary.
void certify(int t,int lo,int hi){
    if(Test(t,lo,hi).run()<=goal)return;
    assert(lo<hi);
    int mid=(lo+hi)/2;
    certify(t,lo,mid);
    certify(t,mid+1,hi);
}
void all(){
    for(int t:{5,4}){
        int hi=56-(8-t);
        vector<int> starts=t==5?vector<int>{52,50,47,42,0}:vector<int>{49,43,0};
        for(int lo:starts){
            certify(t,lo,hi);
            hi=lo-1;
        }
        assert(hi==-1);
    }
}
}
