// Quadratic restrictions on PG(3,5).  Compile with c++ -std=c++17 -O3.
// Only exact operations in F5 and bounded integer counts are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <string>
#include <vector>

namespace {
using std::array;
using std::vector;
using Vec = array<int,4>;
using Set = vector<int>;
constexpr int n = 156, lines = 806;
constexpr int inv[] = {0,1,3,2,4};
void require(bool b) {
    if (!b) throw std::logic_error("failed check");
}
int pack(Vec v) { return v[0]+5*v[1]+25*v[2]+125*v[3]; }
Vec digits(int i) { return {i%5,i/5%5,i/25%5,i/125}; }
vector<Vec> v;
int indexOf[625];
int point(Vec u) {
    for (int a : u) if (a) {
        for (int& b : u) b=b*inv[a]%5;
        int i=indexOf[pack(u)];
        require(v[i]==u);
        return i;
    }
    throw std::logic_error("zero vector");
}
int basis[4], fourth;
int dot[n][n], normal[n][n][n], line[n][n];
Set planesAt[n], linesAt[n], onLine[lines];
int first[n], support[n], factor[n][n];
array<int,2> axes[n][n];

// The normal is -1 precisely for dependent triples (first two distinct).
void geometry() {
    for (int a=1;a<625;++a) {
        Vec u=digits(a);
        if (*std::find_if(u.begin(),u.end(),[](int x){return x!=0;})==1) {
            indexOf[a]=int(v.size());
            v.push_back(u);
        }
    }
    require(v.size()==n);
    for (int i=0;i<4;++i) {
        Vec u{};
        u[i]=1;
        basis[i]=point(u);
    }
    fourth=point({1,1,1,0});
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
        for (int k=0;k<4;++k) dot[i][j]+=v[i][k]*v[j][k];
        dot[i][j]%=5;
        if (!dot[i][j]) planesAt[i].push_back(j);
    }
    int count=0;
    for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
        Set common, points;
        for (int h : planesAt[i]) if (!dot[j][h]) common.push_back(h);
        require(common.size()==6);
        for (int k=0;k<n;++k) {
            int h=-1;
            for (int a : common) if (!dot[k][a]) {
                if (h>=0) { h=-1; break; }
                h=a;
            }
            normal[i][j][k]=normal[j][i][k]=h;
            if (h<0) points.push_back(k);
        }
        require(points.size()==6);
        if (points[0]==j && points[1]==i) {
            require(count<lines);
            onLine[count]=points;
            for (int a : points) {
                linesAt[a].push_back(count);
                for (int b : points) line[a][b]=count;
            }
            ++count;
        }
        // Choose a basis for the two-space modulo i,j.
        int a=-1,b=-1;
        for (int u : basis) if (normal[i][j][u]>=0) {
            if (a<0) a=u;
            else if (normal[i][j][u]!=normal[i][j][a]) { b=u; break; }
        }
        require(a>=0 && b>=0);
        axes[i][j]=axes[j][i]={a,b};
    }
    require(count==lines);
    for (int i=0;i<n;++i) {
        require(planesAt[i].size()==31 && linesAt[i].size()==31);
        support[i]=4-int(std::count(v[i].begin(),v[i].end(),0));
        while (!v[i][first[i]]) ++first[i];
        if (support[i]!=3) continue;
        auto [a,b]=axes[i][basis[first[i]]];
        for (int h : planesAt[i]) factor[i][h]=dot[a][h]*dot[b][h]%5;
    }
}

// The first four points of S are the coordinate basis. The fifth is
// (1,1,1,0). Its surviving coefficient is normalized to 1 (column 0).
// A new equation is reduced from its last variable towards the constant.
constexpr int width=220; // at most 12 + 3*binom(12,2) columns
using Row=array<std::uint8_t,width>;
Row table[width];
bool used[width];
bool insert(Row& r,int columns) {
    for (int i=columns-1;i>0;--i) if (r[i]) {
        Row& s=table[i];
        if (!used[i]) {
            int a=inv[r[i]];
            for (int j=0;j<i;++j) s[j]=a*r[j]%5;
            used[i]=true;
            return true;
        }
        int a=5-r[i];
        for (int j=0;j<i;++j) r[j]=(r[j]+a*s[j])%5;
    }
    return r[0]==0;
}
bool extends(const Set& S) {
    int m=int(S.size()), columns=0, col[16][16];
    require(m>=5 && m<=16 && S[4]==fourth);
    for (int j=4;j<m;++j) {
        for (int i=0;i<4;++i) col[i][j]=-1;
        int b=S[j];
        if (support[b]==3) col[first[b]][j]=columns++;
        for (int i=4;i<j;++i) { col[i][j]=columns; columns+=3; }
    }
    require(columns>0 && columns<=width);
    std::fill(used,used+columns,false);
    Row r;
    // Triples with at most one nonbasis point hold by normalization.
    for (int k=5;k<m;++k) for (int j=4;j<k;++j) for (int i=0;i<j;++i) {
        int h=normal[S[i]][S[j]][S[k]];
        if (h<0) continue;
        std::fill_n(r.begin(),columns,0);
        auto edge=[&](int a,int b,int sign) {
            int c=col[a][b];
            if (c<0) return;
            if (a<4) r[c]=sign*factor[S[b]][h]%5;
            else {
                auto [x,y]=axes[S[a]][S[b]];
                int p=dot[x][h],q=dot[y][h];
                r[c]=sign*p*p%5;
                r[c+1]=sign*p*q%5;
                r[c+2]=sign*q*q%5;
            }
        };
        edge(i,j,1);
        edge(i,k,4);
        edge(j,k,1);
        if (!insert(r,columns)) return false;
    }
    return true;
}

// An affine basis is sorted, with one of its points translated to 0.
// Coordinates here are unnormalized affine triples, packed in base 5.
// Permute (x,y,z,0), subtract the new fourth entry, and scale.
using Frame=array<int,4>;
int affine[125], cost[n][n];
void affineData() {
    for (int i=0;i<125;++i) affine[i]=point(digits(i+125));
    for (int i=0;i<n;++i) if (v[i][3])
    for (int j=0;j<i;++j) if (v[j][3]) {
        int d=-1;
        for (int k : onLine[line[i][j]]) if (!v[k][3]) d=k;
        require(d>=0);
        int s=0;
        Set Q={basis[0],basis[1],basis[2],fourth};
        for (int a : Q) for (int b : Q) if (a<b && normal[a][b][d]<0) ++s;
        cost[i][j]=cost[j][i]=(s==3 ? 10 : s==2 ? 1 : 0);
    }
}
int score(int a,int b,int c,int d) {
    return cost[a][b]+cost[a][c]+cost[a][d]+cost[b][c]+cost[b][d]+cost[c][d];
}
void mark(const Frame& f,int size,std::set<Frame>& seen) {
    for (int z=0;z<size;++z) {
        Vec origin=digits(f[z]), perm={0,1,2,3};
        do {
            for (int scale=1;scale<=4;++scale) {
                Frame g{};
                for (int r=0;r<size;++r) {
                    Vec u=digits(f[r]), w{};
                    int a=perm[3];
                    for (int j=0;j<3;++j) {
                        int b=perm[j];
                        w[j]=scale*(u[b]-origin[b]-u[a]+origin[a]+10)%5;
                    }
                    g[r]=pack(w);
                }
                std::sort(g.begin(),g.begin()+size);
                seen.insert(g);
            }
        } while (std::next_permutation(perm.begin(),perm.end()));
    }
}

struct Stats {
    long long bases=0, survivors=0, nodes=0, tests=0, leaves=0, pairs=0;
};
Stats stats;
int goal, baseSize, minimumScore, weight[n], planeWeight[n], lineWeight[lines];
Set chosen;
std::unordered_map<std::string,bool> cache;

// The score is used only to choose a first affine basis.
bool minimal(int p) {
    if (!v[p][3] || baseSize==7) return true;
    for (int a : chosen) if (v[a][3])
    for (int b : chosen) if (v[b][3] && b<a)
    for (int c : chosen) if (v[c][3] && c<b) {
        int h=normal[a][b][c];
        if (h>=0 && dot[p][h] && score(a,b,c,p)<minimumScore) return false;
    }
    return true;
}
void change(int p,int d) {
    weight[p]+=d;
    for (int h : planesAt[p]) planeWeight[h]+=d;
    for (int l : linesAt[p]) lineWeight[l]+=d;
}
bool allowed(int p) {
    if (weight[p]>=goal-12) return false;
    for (int h : planesAt[p]) if (planeWeight[h]>=goal-8) return false;
    for (int l : linesAt[p]) if (lineWeight[l]>=goal-11) return false;
    if (weight[p]) return true;
    if (!minimal(p)) return false;
    chosen.push_back(p);
    Set extra(chosen.begin()+baseSize,chosen.end());
    std::sort(extra.begin(),extra.end());
    // For this initial support the answer depends only on the extra set.
    std::string key(extra.begin(),extra.end());
    auto [it,fresh]=cache.emplace(key,false);
    if (fresh) {
        ++stats.tests;
        it->second=extends(chosen);
    }
    chosen.pop_back();
    return it->second;
}

// Adding one label at weight u creates u pairs. For an upper bound,
// use the largest available increments, ignoring their order.
bool enoughPairs(int left,const Set& choices) {
    int count=0, supply[4]={};
    for (int p : chosen) count+=weight[p]*(weight[p]-1)/2;
    for (int p : choices) {
        int cap=4;
        for (int l : linesAt[p]) cap=std::min(cap,5-lineWeight[l]+weight[p]);
        for (int h : planesAt[p]) cap=std::min(cap,8-planeWeight[h]+weight[p]);
        for (int a=weight[p];a<cap;++a) ++supply[a];
    }
    for (int a=3;a>=0;--a) {
        int b=std::min(left,supply[a]);
        count+=a*b;
        left-=b;
    }
    return !left && count>=6;
}
void leaf() {
    ++stats.leaves;
    require(goal==16);
    int B=0,J=0;
    for (int a : chosen) B+=weight[a]*(weight[a]-1)/2;
    if (B<6) return;
    ++stats.pairs;
    for (int a : chosen) for (int b : chosen) if (a<b)
    for (int c : chosen) if (b<c && normal[a][b][c]<0) {
        int i=weight[a],j=weight[b],k=weight[c];
        J+=std::min({i*j,i*k,j*k});
    }
    require(2*B+3*J<48);
}
void search(int size,Set choices) {
    ++stats.nodes;
    if (size==goal) { leaf(); return; }
    choices.erase(std::remove_if(choices.begin(),choices.end(),
        [](int p){return !allowed(p);}),choices.end());
    if (choices.empty() || (goal==16 && !enoughPairs(goal-size,choices))) return;
    // A plane with fewer than eight labels outside forces an addition
    // outside. Select one with few choices per missing label.
    int plane=-1, best=0, gap=0;
    for (int h=0;h<n;++h) {
        int missing=8-size+planeWeight[h];
        if (missing<=0) continue;
        int count=0;
        for (int a : choices) count+=dot[a][h]!=0;
        if (!count) return;
        if (plane<0 || count*gap<best*missing) {
            plane=h; best=count; gap=missing;
        }
    }
    // Without a deficient plane, branch on the first addition anywhere.
    Set remaining=choices;
    for (int p : choices) if (plane<0 || dot[p][plane]) {
        bool fresh=!weight[p];
        if (fresh) chosen.push_back(p);
        change(p,1);
        search(size+1,remaining);
        change(p,-1);
        if (fresh) chosen.pop_back();
        remaining.erase(std::find(remaining.begin(),remaining.end(),p));
    }
}

void start(Frame f,int size) {
    int a=affine[f[1]], b=affine[f[2]], c=affine[f[3]];
    chosen={basis[0],basis[1],basis[2],basis[3],fourth,a,b};
    if (size==4) chosen.push_back(c);
    ++stats.bases;
    if (!extends(chosen)) return;
    ++stats.survivors;
    baseSize=int(chosen.size());
    minimumScore=score(basis[3],a,b,c);
    Set pool;
    for (int i=0;i<n;++i) {
        if (size==3) {
            int h=normal[basis[3]][a][b];
            if (bool(v[i][3])==bool(dot[h][i])) continue;
        }
        pool.push_back(i);
    }
    cache.clear();
    for (int i : chosen) change(i,1);
    search(baseSize,pool);
    for (int i : chosen) change(i,-1);
}
void run(int total,int size) {
    goal=total;
    stats={};
    std::set<Frame> seen;
    for (int i=1;i<125;++i) for (int j=i+1;j<125;++j) {
        int h=normal[basis[3]][affine[i]][affine[j]];
        if (h<0) continue;
        if (size==3) {
            // All four initial points at infinity must miss this plane.
            if (!dot[h][basis[0]] || !dot[h][basis[1]] ||
                !dot[h][basis[2]] || !dot[h][fourth]) continue;
            Frame f={0,i,j,0};
            if (!seen.count(f)) {
                mark(f,size,seen);
                start(f,size);
            }
        } else {
            for (int k=j+1;k<125;++k) if (dot[h][affine[k]]) {
                Frame f={0,i,j,k};
                if (!seen.count(f)) {
                    mark(f,size,seen);
                    start(f,size);
                }
            }
        }
    }
    std::cout<<total<<" "<<size<<" "<<seen.size()<<" "<<stats.bases<<" "
             <<stats.survivors<<" "<<stats.nodes<<" "<<stats.tests<<" "
             <<stats.leaves<<" "<<stats.pairs<<std::endl;
}
}
int main() {
    geometry();
    affineData();
    std::cout<<"length rank frames orbits retained nodes systems leaves pairs"<<std::endl;
    run(15,4);
    run(16,3);
    run(16,4);
}
