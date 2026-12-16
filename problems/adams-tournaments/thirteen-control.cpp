// Direct controls on twelve bases and two smaller deletion masses.
#ifdef NDEBUG
#error Require assertions
#endif
#define main original_main
#include "thirteen.cpp"
#undef main
#include <numeric>
#include <sstream>
#include <utility>
#include <map>

static unsigned slowAut(Graph p, int m) {
    std::array<int,9> a{};
    std::iota(a.begin(),a.end(),0);
    unsigned total=0;
    do {
        bool ok=true;
        for(int i=0;i<m&&ok;i++)for(int j=0;j<i;j++)
          if(((p[i]>>j) ^ (p[a[i]]>>a[j]))&1u) {ok=false;break;}
        total+=ok;
    } while(std::next_permutation(a.begin(),a.begin()+m));
    return total;
}

static void smallMass(int m, uint64_t tie, uint64_t one) {
    uint64_t factorial=1;
    for(int i=1;i<=m;i++)factorial*=i;
    auto parents=allBases(m-2,false);
    Count equal=0, strict=0;
    unsigned max_t=0,max_u=0;
    for(Graph p:parents){
        auto aut=slowAut(p,m-2);
        assert(aut);
        H g{};
        std::copy_n(p.begin(),m-2,g.begin());
        for(unsigned x=0;x<(1u<<(m-2));x++) {
            int t=extend(g,m-2,x,1,false);
            if(!t)continue;
            for(unsigned y=0;y<(1u<<(m-1));y++){
                int u=extend(g,m-1,y,2,true);
                if(!u)continue;
                bool reflect=true;
                for(int j=0;j<m;j++)if(pop(g[j])+pop(y)==m-1)reflect=false;
                (reflect ? strict:equal)+=Count(factorial/aut)*(2520/t)*(27720/u);
                max_t=std::max(max_t,unsigned(t));
                max_u=std::max(max_u,unsigned(u));
            }
        }
    }
    std::cout<<"n="<<m<<" bases="<<parents.size()<<" tie="<<digits(equal/69854400)
        <<" strict="<<digits(strict/69854400)<<" max_tu="<<max_t<<","<<max_u<<std::endl;
    assert(equal==Count(tie)*69854400);
    assert(strict==Count(one)*69854400);
}

static Mat checkTree(H data) {
    static thread_local Tree tree;
    Graph p{};
    H h{};
    for(int i=0;i<9;i++)h[i]=p[i]=data[i]&511;
    assert(slowAut(p,9)==automorphisms(p));
    tree.prepare(h);
    tree.make(data[9]&511);
    int base[10][10]{}, disjoint[10][10][10][10]{};
    auto second=[&](auto&& self, int a,int b,int c,int d,unsigned used)->void {
        disjoint[a][b][c][d]++;
        for(int j=0;j<10;j++)if(!(used>>j&1u)&&(data[d]>>j&1u))
           self(self,a,b,c,j,used|(1u<<j));
    };
    auto first=[&](auto&& self,int a,int b,unsigned used)->void {
        base[a][b]++;
        for(int j=0;j<10;j++)if(!(used>>j&1u)) {
            second(second,a,b,j,j,used|(1u<<j));
            if(data[b]>>j&1u) self(self,a,j,used|(1u<<j));
        }
    };
    for(int i=0;i<10;i++)first(first,i,i,1u<<i);
    for(int a=0;a<10;a++)for(int b=0;b<10;b++){
        assert(tree.base[a][b]==base[a][b]);
        for(int c=0;c<10;c++)for(int d=0;d<10;d++)
           assert(tree.whole[b][c][d][a]==disjoint[a][b][c][d]);
    }
    auto P=tree.add(data[10]);
    Mat path{};
    auto dfs=[&](auto&& self,int a,int b,unsigned used)->void{
        path[a][b]++;
        for(int c=0;c<11;c++) if(!(used>>c&1u)&&(data[b]>>c&1u))
            self(self,a,c,used|(1u<<c));
    };
    for(int i=0;i<11;i++)dfs(dfs,i,i,1u<<i);
    assert(path==P);
    return P;
}

struct Summary {uint64_t valid=0, nonnegative=0, cases=0;};
template<int d>
void checkExtrema(H g, Mat p,bool dual,Summary &summary) {
    Stats stats;
    std::ostringstream reports;
    auto* old=std::cerr.rdbuf(reports.rdbuf());
    test<d>(g,p,dual,stats);
    std::cerr.rdbuf(old);
    if(dual){
        for(int i=0;i<11;i++) {
            g[i]^=2047^(1u<<i);
            for(int j=0;j<i;j++)std::swap(p[i][j],p[j][i]);
        }
    }
    int sums[2048][11]{};
    for(int S=0;S<2048;S++)for(int i=0;i<11;i++)for(int j=0;j<11;j++)
        if(!(S>>j&1))sums[S][i]+=p[i][j];
    auto evaluate=[&](unsigned X,unsigned Y){
        int change=0;
        for(int i=0;i<11;i++){
            if(X>>i&1)change+=sums[Y][i];
            if(Y>>i&1)change-=sums[X][i];
        }
        return change;
    };
    auto feasible=[&](unsigned X,unsigned Y){
        if(pop(X)!=d-1||pop(Y)<d||pop(Y)>12-d||pop(X&Y)<2)return false;
        for(int i=0;i<11;i++){
            int k=pop(g[i])+2-((X>>i)&1)-((Y>>i)&1);
            if(k<d||k>12-d)return false;
        }
        return true;
    };
    std::map<std::pair<unsigned,int>,int> bad;
    summary.cases++;
    for(unsigned X=0;X<2048;X++)if(pop(X)==d-1)for(unsigned Y=0;Y<2048;Y++){
        if(!feasible(X,Y))continue;
        summary.valid++;
        int delta=evaluate(X,Y);
        if(delta>=0){
            auto &best=bad[{X,pop(X&~Y)}];
            best=std::max(best,delta);
        }
    }
    summary.nonnegative+=bad.size();
    assert(stats.bad==bad.size());
    std::istringstream log(reports.str());
    for(uint64_t k=0;k<stats.bad;k++){
        int d0,delta;
        std::string s;
        assert(log>>s>>s>>s>>d0>>s>>delta>>s);
        assert(d0==d);
        unsigned rows[13]{};
        for(auto &r:rows)assert(log>>r);
        unsigned X=rows[12]^2048u,Y=rows[11];
        assert(feasible(X,Y));
        for(int j=0;j<11;j++)assert((rows[j]&2047)==g[j]);
        auto key=std::make_pair(X,pop(X&~Y));
        assert(bad.count(key)&&bad.at(key)==delta&&evaluate(X,Y)==delta);
        bad.erase(key);
    }
    assert(bad.empty());
}
int main(){
    smallMass(8,83207040,5779200);
    smallMass(9,25664595712ULL,5130099072ULL);
    Summary count[2];
    unsigned randstate=0x6f31d493;
    auto rnd=[&](){randstate=randstate*1664525u+1013904223u;return randstate;};
    int cases=0;
    for(int sample=-1;sample<11;sample++){
        H g{};
        for(int i=0;i<11;i++)for(int j=i+1;j<11;j++){
            bool out=sample==-1||j-i<=5;
            if(sample>0&&sample<4&&i==0&&j<=sample)out=!out;
            if(sample>=4&&sample<=6&&((i==0&&j<=sample-3)||(j==10&&i>=13-sample)))out=!out;
            if(sample>=7&&rnd()%5==0)out=!out;
            g[out?i:j]|=1u<<(out?j:i);
        }
        auto P=checkTree(g);
        ++cases;
        for(int synthetic=0;synthetic<=1;synthetic++) {
            if(synthetic)for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(i!=j)
                P[i][j]=1+(rnd()%24==0?int(rnd()%100000):0);
            for(int dual=0;dual<=1;dual++){
               checkExtrema<4>(g,P,dual,count[synthetic]);
               checkExtrema<5>(g,P,dual,count[synthetic]);
            }
        }
    }
    std::cout<<cases<<" parent tests matched all paths, all disjoint pairs, all automorphism counts"<<std::endl;
    for(auto s:count)std::cout<<"cases="<<s.cases<<" valid="<<s.valid<<" nonnegative="<<s.nonnegative<<std::endl;
    assert(count[0].nonnegative==0&&count[1].nonnegative==5942);
    assert(count[0].valid==3293818 && count[1].valid==3293818);
}
