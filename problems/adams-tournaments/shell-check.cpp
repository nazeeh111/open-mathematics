// Standalone verifier. Delete x, count paths on O and B, and look for
// an injective assignment of positive units to negative divisors.
// c++ -O3 -std=c++17 shell-check.cpp -o check && ./check < shell-choices.txt
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Key=uint64_t;
using Counts=array<int,64>;
using Quad=array<int,4>;
using Profile=vector<int>;

static int bit(int i) { return 1<<i; }
static bool has(int a,int i) { return (a&bit(i))!=0; }
static int countBits(int a) { return __builtin_popcount(unsigned(a)); }

// Check the two representatives against all 64 labelled tournaments.
static const Quad reps[]={{2,4,9,3},{10,12,9,0}};
static void checkShapes() {
    int freq[3]{};
    for(int orient=0;orient<64;orient++) {
        Quad row{};
        int k=0;
        for(int i=0;i<4;i++) for(int j=0;j<i;j++)
            if(has(orient,k++)) row[i]|=bit(j); else row[j]|=bit(i);
        if(any_of(row.begin(),row.end(),[](int m){return countBits(m)==3;})) {
            freq[2]++;
            continue;
        }
        Quad p{0,1,2,3};
        set<int> matches;
        do {
            Quad v{};
            for(int a=0;a<4;a++) for(int b=0;b<4;b++)
                if(has(row[p[a]],p[b])) v[a]|=bit(b);
            for(int h:{0,1}) if(v==reps[h]) matches.insert(h);
        } while(next_permutation(p.begin(),p.end()));
        assert(matches.size()==1);
        freq[*matches.begin()]++;
    }
    cout<<"labelled "<<freq[0]<<" "<<freq[1]<<" source "<<freq[2]<<"\n";
}

// Vertex labels here are the t terminals first, then the four members of O.
// No arc of B is specified. Test a shortcut by trying each middle label.
struct Local {
    int t;
    bool a[10][10]{};
    int out[4]{},eligible=0,highest=0;
    Local(const Profile& h,const Quad& core) : t((int)h.size()) {
        for(int i=0;i<4;i++) {
            for(int j=0;j<4;j++) a[t+i][t+j]=has(core[i],j);
            for(int j=0;j<t;j++) {
                a[t+i][j]=has(h[j],i);
                a[j][t+i]=!a[t+i][j];
            }
            for(int j=0;j<4+t;j++) out[i]+=a[t+i][j];
            if(countBits(core[i])>=2) {
                eligible|=bit(i);
                highest=max(highest,out[i]);
            }
        }
    }
    bool retain() const {
        for(int i=0;i<4;i++) if(out[i]<4) return false;
        for(int u=t;u<t+4;u++) for(int v=t;v<t+4;v++) if(a[u][v]) {
            bool forward=false,back=false;
            for(int z=0;z<t+4;z++) {
                forward|=a[u][z]&&a[z][v];
                back|=a[v][z]&&a[z][u];
            }
            if(back && !forward) return false;
        }
        return true;
    }
};

struct Verify {
    int t;
    // One bit per support. present[i] encodes all supports that require i.
    Key universe=0, present[6]{}, allowed[64]{};
    unordered_map<Key,int> ids;
    vector<Key> mon;
    vector<Counts> coeff;
    vector<vector<int>> lower;
    vector<int> sorted;
    long long positive=0, negative=0;
    explicit Verify(int t) : t(t) {
        for(int s=0;s<bit(t);s++) {
            Key k=Key(1)<<s;
            universe|=k;
            for(int i=0;i<t;i++) if(has(s,i)) present[i]|=k;
            for(int v=0;v<bit(t);v++) if((s&v)==s) allowed[v]|=k;
        }
    }

    void add(Key term,Key states,int delta) {
        auto [it,fresh]=ids.emplace(term,(int)mon.size());
        if(fresh) { mon.push_back(term); coeff.push_back(Counts{}); }
        Counts& bucket=coeff[it->second];
        while(states) {
            bucket[__builtin_ctzll(states)]+=delta;
            states&=states-1;
        }
    }

    // Without x a positive path starts in O and ends in the selected set,
    // including a singleton. A negative path starts in that set and ends in B.
    void extend(const Local& g,int chosen,int v,int used,bool loss,Key term,Key states) {
        bool gain=v>=t && has(chosen,v-t);
        if(gain || (loss && v<t))
            add(term,states&allowed[used&(bit(t)-1)],gain?1:-1);
        if(gain && !loss) return;
        for(int j=0;j<t+4;j++) if(!has(used,j)) {
            Key z=term, next=states;
            if(v<t && j<t) z|=Key(1)<<(6*j+v);
            else if(!g.a[v][j]) {
                if(v>=t) continue;
                next&=present[v];
            }
            extend(g,chosen,j,used|bit(j),loss,z,next);
        }
    }

    void reindex() {
        if(mon.size()==lower.size()) return;
        // Padding by zero coefficients cannot change matchability.
        for(size_t i=0;i<mon.size();i++) {
            Key k=mon[i];
            for(Key r=k;r;r=(r-1)&k) add(r,0,0);
        }
        assert(ids.count(0));
        sorted.clear();
        lower.assign(mon.size(),{});
        for(int i=0;i<(int)mon.size();i++) if(mon[i]) {
            sorted.push_back(i);
            for(Key r=(mon[i]-1)&mon[i];;r=(r-1)&mon[i]) {
                lower[i].push_back(ids.at(r));
                if(!r) break;
            }
        }
        auto smaller=[&](int i,int j) {
            int d=__builtin_popcountll(mon[i])-__builtin_popcountll(mon[j]);
            return d ? d<0 : mon[i]<mon[j];
        };
        sort(sorted.begin(),sorted.end(),smaller);
        for(int i:sorted) sort(lower[i].rbegin(),lower[i].rend(),smaller);
    }

    // An injection in the bipartite graph with unit copies. For the few
    // polynomials where bulk cancellation stalls, insert one unit at a time
    // and reassign previous owners along alternating paths.
    vector<int> left, capacity;
    vector<vector<int>> owner;
    vector<int> seen;
    int phase=0;
    bool match(int i) {
        for(int j:lower[i]) if(capacity[j] && seen[j]!=phase) {
            seen[j]=phase;
            if((int)owner[j].size()<capacity[j]) {
                owner[j].push_back(i);
                return true;
            }
            for(int& previous:owner[j]) if(match(previous)) {
                previous=i;
                return true;
            }
        }
        return false;
    }

    void verifySupport(int s) {
        if(coeff[ids.at(0)][s]>0) {
            cerr<<"Positive constant at support "<<s<<"\n";
            exit(1);
        }
        int m=(int)mon.size();
        left.resize(m);
        for(int i=0;i<m;i++) {
            int value=coeff[i][s];
            left[i]=value;
            positive+=max(value,0);
            negative+=max(-value,0);
        }
        for(int i:sorted) if(left[i]>0) {
            for(int j:lower[i]) if(left[j]<0) {
                assert((mon[i]&mon[j])==mon[j] && i!=j);
                int mass=min(left[i],-left[j]);
                left[i]-=mass;
                left[j]+=mass;
                if(!left[i]) break;
            }
            if(left[i]) {
                phase=0;
                seen.assign(m,0);
                owner.assign(m,{});
                capacity.resize(m);
                for(int k=0;k<m;k++) capacity[k]=max(-coeff[k][s],0);
                for(int k:sorted) for(int u=0;u<coeff[k][s];u++) {
                    ++phase;
                    bool ok=match(k);
                    if(!ok) {
                        cerr<<"No assignment at support "<<s<<"\n";
                        exit(1);
                    }
                }
                // Check the assignment directly, independent of the search.
                for(int j=0;j<m;j++) left[j]=max(coeff[j][s],0);
                for(int j=0;j<m;j++) {
                    assert((int)owner[j].size()<=capacity[j]);
                    for(int k:owner[j]) {
                        assert((mon[k]&mon[j])==mon[j] && k!=j);
                        --left[k];
                    }
                }
                for(int x:left) assert(x==0);
                return;
            }
        }
    }

    void check(const Local& g,int chosen) {
        fill(coeff.begin(),coeff.end(),Counts{});
        for(int i=0;i<4;i++)
            extend(g,chosen,t+i,bit(t+i),has(chosen,i),0,universe);
        reindex();
        for(int s=0;s<bit(t);s++) verifySupport(s);
    }
};

int main() {
    checkShapes();
    map<Profile,int> table[7][2];
    int t,kind,head;
    string line;
    while(getline(cin,line)) {
        istringstream row(line);
        if(!(row>>t>>kind) || t<0 || t>6 || (kind!=0 && kind!=1)) return 2;
        Profile h(t);
        for(int& v:h) if(!(row>>v)) return 2;
        string extra;
        if(!(row>>head) || (row>>extra)) return 2;
        if(head!=1 && head!=2 && head!=4 && head!=8) return 2;
        if(!table[t][kind].emplace(h,head).second) return 2;
    }
    if(!cin.eof() || cin.bad()) return 2;
    cout<<"t type profiles best other supports positive negative\n";
    long long total=0, supports=0;
    for(t=0;t<=6;t++) for(kind=0;kind<2;kind++) {
        Verify proof(t);
        auto& cert=table[t][kind];
        int best=0,other=0;
        // Stars and bars, with t selected star positions and fourteen bars.
        for(int stars=0;stars<bit(14+t);stars++) if(countBits(stars)==t) {
            Profile h;
            int column=1;
            for(int j=0;j<t+14;j++)
                if(has(stars,j)) h.push_back(column); else ++column;
            Local g(h,reps[kind]);
            if(!g.retain()) continue;
            auto entry=cert.find(h);
            if(entry==cert.end()) { cerr<<"Missing profile\n"; return 2; }
            int chosen=entry->second;
            cert.erase(entry);
            proof.check(g,chosen);
            if((chosen&g.eligible) && g.out[__builtin_ctz(chosen)]==g.highest) best++;
            else {
                if(t!=6 || kind!=0 || chosen!=2) return 2;
                other++;
            }
        }
        assert(cert.empty());
        int count=best+other;
        total+=count;
        supports+=count*bit(t);
        cout<<t<<" "<<kind<<" "<<count<<" "<<best<<" "<<other
            <<" "<<count*bit(t)<<" "<<proof.positive<<" "<<proof.negative<<endl;
    }
    cout<<"verified "<<total<<" profiles and "<<supports<<" supports\n";
}
