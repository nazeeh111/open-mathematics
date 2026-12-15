// Independent enumeration for the five-letter theorem. C++20, no libraries.
// The data file supplies X. The two transversal lists below are printed in the paper.
// Every surviving choice is checked against all completions and colorings.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using Mask = array<uint64_t,6>;
using Set = vector<int>;
using Triple = array<Set,3>;
constexpr int P=16807;
int coords[P][5],lo[49][49],hi[343][343];
Mask field[P];
unsigned boundary[P];
int add(int a,int b) {
    int k=0;
    for(int j=1;j<P;j*=7) k+=j*((a/j%7+b/j%7)%7);
    return k;
}
int shift(int a,int b){return lo[a%49][b%49]+hi[a/49][b/49];}
bool near5(int a,int b){
    for(int j=0;j<5;j++){
        int r=abs(coords[a][j]-coords[b][j]);
        if(r>1&&r<6)return false;
    }
    return true;
}
bool overlap(const Mask &u,const Mask &v){
    uint64_t m=0;
    for(unsigned i=0;i<6;i++)m|=u[i]&v[i];
    return m;
}
int count(const Mask &x){
    int n=0;
    for(auto z:x)n+=popcount(z);
    return n;
}
void insert(Mask &a,const Mask &b){
    for(unsigned i=0;i<6;i++)a[i]|=b[i];
}
Set readX(const char *name){
    ifstream f(name);
    assert(f.good());
    string s((istreambuf_iterator<char>(f)),{});
    auto key=s.find("\"X\":");
    assert(key!=string::npos);
    auto a=s.find('[',key),b=s.find(']',a);
    assert(a<b&&b<s.size());
    Set xs;
    while(++a<b){
        if(s[a]<'0'||s[a]>'9')continue;
        size_t n;
        int p=stoi(s.substr(a),&n);
        assert(0<=p&&p<P);
        xs.push_back(p);
        a+=n-1;
    }
    sort(xs.begin(),xs.end());
    assert(xs.size()==367);
    return xs;
}
void sortAll(Triple &s){for(auto &a:s)sort(a.begin(),a.end());}
int reflect(int a){
    int x=0;
    for(int j=4;j>=0;j--)x=7*x+(11-4*(j%2)-coords[a][j])%7;
    return x;
}

// For the secondary objective the target is fixed in the physical coordinates.
int paint[P]; // 0 for even-only, 1 for odd-only and 2 for mixed
Set strange;
using Profile=array<int,6>;
set<Profile> allProfiles;
void palette(const Set& X) {
    const Set endpoints{1553,3716,13158,13358,14027,14329,14733,15996,
                        6110,10708,12277,13065,13677,15075,15910,16046};
    Set even,odd;
    for(int y:X){
        bool hit=any_of(endpoints.begin(),endpoints.end(),[&](int x){return near5(x,y);});
        (hit?odd:even).push_back(y);
    }
    assert(even.size()==322&&odd.size()==45);
    int pure=0;
    for(int z=0;z<P;z++){
        bool e=any_of(even.begin(),even.end(),[&](int x){return near5(x,z);});
        bool o=any_of(odd.begin(),odd.end(),[&](int x){return near5(x,z);});
        assert(e||o);
        paint[z]=e?(o?2:0):1;
        if(!e)strange.push_back(z);
        if(!o)++pure;
    }
    assert(pure==9780&&strange.size()==104);
}
void collect(const Set& K,const Set& R,const Set& back,int live,unsigned f) {
    for(int h=0;h<2;h++){
        auto value=[&](int x){return paint[h?reflect(x):x];};
        Profile q{};
        auto add=[&](int k,int x){int p=value(x);if(p<2)q[2*k+p]++;};
        for(int z:K){
            add(0,z);
            add(2,back[z]);
        }
        for(int i=0;i<10;i++){
            // Each completion takes one point from each end edge.
            // Its pure counts do not depend on the choice.
            assert(value(R[2*i])==value(R[2*i+1]));
            add(live>>i&1,R[2*i]);
            add(2,back[R[2*i+(f>>(2*i+1)&1)]]);
        }
        allProfiles.insert(q);
    }
}
void outside() {
    set<Profile> best;
    int highest=0;
    for(auto q:allProfiles){
        bool dom=false;
        for(auto r:allProfiles){
            if(q!=r && equal(q.begin(),q.begin()+4,r.begin()) && q[4]<=r[4] && q[5]<=r[5])dom=true;
            int weight=q[0]*r[1]+q[1]*r[0]+q[2]*r[5]+q[3]*r[4]+q[4]*r[3]+q[5]*r[2];
            highest=max(highest,weight);
        }
        if(!dom)best.insert(q);
    }
    const set<Profile> reference{{320,39,2,6,212,2},{321,38,1,7,213,1},
                                 {317,36,2,6,212,2},{318,35,1,7,213,1}};
    assert(allProfiles.size()==28&&best==reference&&highest==27512);
    cout<<"PASS 28 profiles, "<<best.size()<<" undominated at fixed B, "
        <<highest<<" outside\n"<<flush;
}

// The two input codes and the auxiliary code need not have a common
// coordinate system. Check all relative positions of the first two,
// and independently test the reflected case against the auxiliary core.
void placement(const Set &K,const Set &R) {
    Set other,common,l,r;
    for(int x:K)other.push_back(reflect(x));
    sort(other.begin(),other.end());
    for(int x:K){
        if(binary_search(other.begin(),other.end(),x))common.push_back(x);
        else l.push_back(x);
    }
    for(int x:other)if(!binary_search(K.begin(),K.end(),x))r.push_back(x);
    assert(common.size()==342&&l.size()==15&&r.size()==15);
    Set ring=l;ring.insert(ring.end(),r.begin(),r.end());
    Set whole=ring;whole.insert(whole.end(),R.begin(),R.end());
    Set all=K;all.insert(all.end(),R.begin(),R.end());
    for(int x=0;x<P;x++){
        bool open=none_of(common.begin(),common.end(),[&](int y){return near5(x,y);});
        assert(open==(find(whole.begin(),whole.end(),x)!=whole.end()));
    }
    for(int x:ring){
        assert(count_if(ring.begin(),ring.end(),[&](int y){return near5(x,y);})==3);
        for(int y:R)assert(!near5(x,y));
    }
    Set walk={l.front()};
    for(size_t i=0;i<walk.size();i++)
        for(int y:ring)if(near5(y,walk[i])&&find(walk.begin(),walk.end(),y)==walk.end())walk.push_back(y);
    assert(walk.size()==30);
    int negative[P];
    for(int a=0;a<P;a++){
        int v=0;
        for(int j=4;j>=0;j--)v=v*7+(7-coords[a][j])%7;
        negative[a]=v;
    }
    int same=0,mirrored=0,runner=0;
    int hits22=0,hits34=0,hits37=0;
    array<int,5> axis={0,1,2,3,4};
    do{
        for(int b=0;b<32;b++){
            auto linear=[&](int a){
                int w=0;
                for(int j=4;j>=0;j--){
                    int z=coords[a][axis[j]];
                    w=w*7+((b>>j&1)?(7-z)%7:z);
                }
                return w;
            };
            array<int,P> nc{};
            // Coefficient at t is the number of solutions of v-Au=t.
            for(int x:all){
                int y=negative[linear(x)];
                for(int z:all)++nc[shift(y,z)];
            }
            for(int t=0;t<P;t++){
                if(nc[t]==202)++runner;
                if(nc[t]<203)continue;
                Set kk,rr;
                for(int x:K)kk.push_back(shift(linear(x),t));
                for(int x:R)rr.push_back(shift(linear(x),t));
                sort(kk.begin(),kk.end());
                sort(rr.begin(),rr.end());
                Set old=R;
                sort(old.begin(),old.end());
                assert(old==rr);
                if(kk==K){assert(nc[t]==377);same++;}
                else{assert(kk==other&&nc[t]==362);mirrored++;}
            }
            // Here the input and output play different roles.
            nc.fill(0);
            for(int x:K){
                int y=negative[linear(x)];
                for(int z:strange)++nc[shift(y,z)];
            }
            for(int t=0;t<P;t++){
                if(nc[t]==22)++hits22;
                if(nc[t]<=22)continue;
                Set kk;
                for(int x:K)kk.push_back(shift(linear(x),t));
                sort(kk.begin(),kk.end());
                if(nc[t]==37){assert(kk==K);hits37++;}
                else {assert(nc[t]==34&&kk==other);hits34++;}
            }
            // A common hit of the two whole halves excludes this
            // translation. Interleave adjacent pairs for early exit.
            int w[30];
            for(int i=0;i<30;i++)w[i]=linear(walk[i]);
            for(int t=0;t<P;t++){
                Mask left{},right{};
                bool blocked=false;
                for(int i=0;i<30;i++){
                    auto &side=binary_search(l.begin(),l.end(),walk[i])?left:right;
                    insert(side,field[shift(w[i],t)]);
                    if(overlap(left,right)){blocked=true;break;}
                }
                assert(blocked);
            }
        }
    }while(next_permutation(axis.begin(),axis.end()));
    assert(same==5&&mirrored==5&&runner==25);
    assert(hits22==20&&hits34==5&&hits37==5);
    cout<<"PASS overlap counts 377:5 362:5 202:25 and no reflected pose\n"<<flush;
}

// Enumerate all admissible sign choices in the physical coordinates of
// each of the two active systems. The other set may depend on the strip.
struct State {
    int signs;
    Set hit;
    bitset<P> neighbors;
};
void strips(const set<Set>& aux) {
    assert(aux.size()==1944);
    const int numStates[4]={13120,1940,160,8};
    const int numPairs[4]={123520,10320,480,12};
    array<int,4> states{},pairs{};
    using Record=pair<unsigned,Set>;
    vector<Record> records;
    for(auto& y:aux) {
        Set body;
        unsigned live=1023;
        for(int z:y)if(auto u=boundary[z]){
            body.push_back(z);
            for(int i=0;i<10;i++)if(((u>>(2*i))&3)==3)live&=~(1u<<i);
        }
        if(popcount(live)>=7)records.emplace_back(live,body);
    }
    assert(records.size()==524);
    vector<bitset<P>> area(P);
    Set offsets;
    for(int x=0;x<P;x++)if(near5(x,0))offsets.push_back(x);
    assert(offsets.size()==243);
    for(int x=0;x<P;x++)if(boundary[x])
        for(int h:offsets)area[x].set(shift(x,h));
    for(unsigned active=0;active<1024;active++) {
        int k=popcount(active);
        if(k<7)continue;
        vector<State> trials;
        for(unsigned x=0;x<1024;x++)if(!(x&~active)){
            unsigned plus=0,minus=0;
            for(int i=0;i<10;i++)if(active>>i&1){
                int d=(x>>i)&1;
                plus|=1u<<(2*i+d);
                minus|=1u<<(2*i+1-d);
            }
            for(auto& [live,body]:records)if((live&active)==active) {
                bool valid=true;
                Set marked;
                for(int z:body)if(boundary[z]&plus){
                    if(boundary[z]&minus){valid=false;break;}
                    marked.push_back(z);
                }
                if(valid){
                    assert(!marked.empty());
                    State t{int(x),marked,{}};
                    for(int z:marked)t.neighbors|=area[z];
                    trials.push_back(std::move(t));
                }
            }
        }
        states[k-7]+=int(trials.size());
        for(size_t i=0;i<trials.size();i++)for(size_t j=0;j<i;j++) {
            bool sep=true;
            for(int x:trials[i].hit)if(trials[j].neighbors[x]){sep=false;break;}
            if(sep){
                assert(unsigned(trials[i].signs^trials[j].signs)==active);
                ++pairs[k-7];
            }
        }
    }
    for(int k=0;k<4;k++){
        assert(states[k]==numStates[k] && pairs[k]==numPairs[k]);
        cout<<"PASS "<<k+7<<" active, "<<states[k]<<" states, "<<pairs[k]<<" separated\n";
    }
}

int main(int argc,char**argv) {
    assert(argc==2 || (argc==3 && string(argv[2])=="--placement-only"));
    const Set X=readX(argv[1]);
    for(int a=0;a<P;a++)for(int j=0,r=a;j<5;j++,r/=7)coords[a][j]=r%7;
    for(int a=0;a<49;a++)for(int b=0;b<49;b++)lo[a][b]=add(a,b);
    for(int a=0;a<343;a++)for(int b=0;b<343;b++)hi[a][b]=49*add(a,b);
    for(int x:X)for(int y:X)assert(x==y||!near5(x,y));
    Set K,alt(P,-1);
    for(int z=0;z<P;z++){
        Set meet;
        for(int x:X)if(near5(x,z))meet.push_back(x);
        if(meet.size()==1&&z!=meet[0]){
            assert(alt[meet[0]]<0);
            alt[meet[0]]=z;
        }
    }
    Set R;
    for(int x:X){
        if(alt[x]<0)K.push_back(x);
        else{R.push_back(x);R.push_back(alt[x]);}
    }
    assert(K.size()==357&&R.size()==20);
    int mate[10];
    for(int i=0;i<10;i++){
        Set match;
        for(int j=0;j<10;j++){
            assert(near5(R[2*i],R[2*j+1])==(i==j));
            if(i!=j&&near5(R[2*i+1],R[2*j+1]))match.push_back(j);
        }
        assert(match.size()==1);
        mate[i]=match[0];
    }
    for(int a=0;a<P;a++){
        for(int i=0;i<357;i++)if(near5(a,K[i]))field[a][i/64]|=uint64_t(1)<<(i%64);
        for(int i=0;i<20;i++)if(near5(a,R[i]))boundary[a]|=1u<<i;
        assert((count(field[a])==0)==(find(R.begin(),R.end(),a)!=R.end()));
    }
    palette(X);
    placement(K,R);
    if(argc==3)return 0;
    vector<unsigned> fills;
    for(int b=0;b<1024;b++){
        unsigned x=0;
        for(int i=0;i<10;i++){
            if((b>>i&1)&&(b>>mate[i]&1)){x=0;break;}
            x|=1u<<(2*i+(b>>i&1));
        }
        if(x)fills.push_back(x);
    }
    assert(fills.size()==243);
    for(int i=0;i<P;i++)if(count(field[i])==1&&!binary_search(K.begin(),K.end(),i))
        for(unsigned f:fills)assert(boundary[i]&f);

    array<int,5> perm={0,1,2,3,4};
    set<Triple> winners;
    vector<Set> stabilizer;
    set<Set> auxiliary;
    long long inspected=0, survivors=0, descriptions=0;
    int maximum=0, neutral=0;
    do{
        for(int b=0;b<32;b++){
            auto linear=[&](int p){
                int s=0;
                for(int j=4;j>=0;--j){
                    int x=coords[p][perm[j]];
                    s=s*7+((b>>j&1)?(7-x)%7:x);
                }
                return s;
            };
            int d[20],r[20];
            for(int j=0;j<20;j++)d[j]=linear(R[j]);
            for(int t=0;t<P;t++){
                inspected++;
                int valid=1023, misses=0;
                for(int i=0;i<10;i++){
                    int x=r[2*i]=shift(t,d[2*i]);
                    int y=r[2*i+1]=shift(t,d[2*i+1]);
                    if(overlap(field[x],field[y])){
                        valid^=1<<i;
                        if(++misses>=4)break;
                    }
                }
                if(misses>=4)continue;
                survivors++;
                assert(valid==1023);
                auto apply=[&](int p){return shift(t,linear(p));};
                Set back(P);
                for(int x=0;x<P;x++)back[apply(x)]=x;
                for(unsigned f:fills) {
                    Set Y;
                    for(int z:K)Y.push_back(back[z]);
                    for(int i=0;i<20;i++)if(f>>i&1)Y.push_back(back[R[i]]);
                    sort(Y.begin(),Y.end());
                    assert(Y.size()==367);
                    auxiliary.insert(Y);
                }
                if(all_of(X.begin(),X.end(),[&](int e){return binary_search(X.begin(),X.end(),apply(e));})){
                    Set u(P);
                    for(int e=0;e<P;e++)u[e]=apply(e);
                    stabilizer.push_back(u);
                }
                for(int selected=valid;selected;selected=(selected-1)&valid){
                    int width=popcount((unsigned)selected);
                    if(width<8)continue;
                    for(int h=selected;;h=(h-1)&selected){
                        bool ok=true;
                        Mask left{},right{};
                        unsigned hl=0,hr=0;
                        for(int i=0;i<10;i++)if(selected>>i&1){
                            if((selected>>mate[i]&1)&&!(((h>>i)^(h>>mate[i]))&1)){
                                ok=false;break;
                            }
                            int a=r[2*i+(h>>i&1)],c=r[2*i+1-(h>>i&1)];
                            insert(left,field[a]);insert(right,field[c]);
                            hl|=boundary[a];hr|=boundary[c];
                        }
                        if(ok&&!overlap(left,right))for(unsigned f:fills){
                            if(f&hl&hr)continue;
                            int a=count(left)+popcount(hl&f);
                            int c=count(right)+popcount(hr&f);
                            int n=367-a-c;
                            maximum=max(maximum,width);
                            assert(width<=8);
                            collect(K,R,back,selected,f);
                            neutral=max(neutral,n);
                            assert(n<=322);
                            if(n==322){
                                assert(f==0x55555&&min(a,c)==19&&max(a,c)==26);
                                Triple parts;
                                for(int x:K)parts[0].push_back(apply(x));
                                for(int j=0;j<10;j++){
                                    if(!(selected>>j&1)){
                                        assert(selected>>mate[j]&1);
                                        parts[0].push_back(r[2*j]);
                                    }else{
                                        parts[1].push_back(r[2*j+(h>>j&1)]);
                                        parts[2].push_back(r[2*j+1-(h>>j&1)]);
                                    }
                                }
                                sortAll(parts);winners.insert(parts);descriptions++;
                            }
                        }
                        if(!h)break;
                    }
                }
            }
        }
    }while(next_permutation(perm.begin(),perm.end()));
    assert(inspected==64538880&&survivors==40&&descriptions==100);
    assert(maximum==8&&neutral==322&&winners.size()==20&&stabilizer.size()==5);
    int classes=0;
    set<Triple> unseen=winners;
    while(!unseen.empty()){
        auto a=*unseen.begin();
        classes++;
        for(auto &m:stabilizer){
            auto u=a;
            for(auto &row:u)for(int &x:row)x=m[x];
            sortAll(u);
            assert(unseen.erase(u)==1);
            swap(u[1],u[2]);
            assert(unseen.erase(u)==1);
        }
    }
    assert(classes==2);
    outside();
    strips(auxiliary);
    cout<<"PASS "<<inspected<<" isometries, "<<survivors<<" survivors, "
        <<winners.size()<<" normalized winners, "<<classes<<" classes, "
        <<"maxima "<<maximum<<" and "<<neutral<<'\n';
}
