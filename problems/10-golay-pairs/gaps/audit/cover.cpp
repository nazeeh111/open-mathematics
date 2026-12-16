// Standalone certification of the repeating families. No functions imported.
// Each form is a bit vector in descending distance from the two ends, with
// a separate constant after all the variables. No sign-gauge restrictions.
// Use five outer layers. Project to canonical row spaces, then test integer
// lags by branching on actual physical endpoint signs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

constexpr int WIDTH=120, MAX=16*WIDTH, WMAX=1+MAX/64;
using Word=uint64_t;
using Form=array<Word,WMAX>;
using Layer=vector<Form>;
int w,dim,C,N;
inline bool bit(const Form& x,int i) { return (x[i/64]>>(i%64))&1; }
inline void flip(Form& x,int i) { x[i/64]^=Word(1)<<(i%64); }
inline void add(Form& x,const Form& b,int start) {
    for(int j=start;j<N;++j) x[j]^=b[j];
}
// Remove the innermost group after eliminating it, remap the remaining groups.
Form reindex(Form u) {
    Form out{};
    if(bit(u,C)) { flip(out,C); flip(u,C); }
    int j=dim/64, b=dim%64;
    for(int a=0;j+a<N;++a){
        out[a]|=u[j+a]>>b;
        if(b && j+a+1<N) out[a]|=u[j+a+1]<<(64-b);
    }
    return out;
}

struct System {
    bool used[MAX];
    Form rows[MAX];
    bool bad;
    void start(){ fill(used,used+C,false); bad=false; }
    // Eliminate pivot variables. If full, continue through free variables.
    int reduce(Form& x,bool full,int from=0)const {
        for(int j=from/64;j<N;++j){
            Word todo=x[j];
            if(j==from/64) todo&=(~Word(0))<<(from%64);
            while(todo) {
                int k=__builtin_ctzll(todo), p=64*j+k;
                if(p==C) return C;
                if (used[p]) add(x,rows[p],j);
                else if(!full) return p;
                todo=(k==63?0:x[j]&((~Word(0))<<(k+1)));
            }
        }
        return -1;
    }
    int take(Form x){
        int p=reduce(x,false);
        if(p==C){ bad=true; return C; }
        if(p>=0) { used[p]=true; rows[p]=x; }
        return p;
    }
    void insert(const Layer& input){
        for(const auto& f:input) if(take(f)==C) return;
    }
    Layer output(){
        assert(!bad);
        Layer out;
        for(int i=C-1;i>=dim;--i) if(used[i]){
            auto& x=rows[i];
            reduce(x,true,i+1);
            out.push_back(reindex(x));
        }
        return out;
    }
} core,front,temp;
struct State {
    bool bad=false;
    Layer rows;
    string encode()const {
        if(bad) return "!";
        string s;
        s.reserve(rows.size()*8*N);
        for(const auto& f: rows)
            s.append(reinterpret_cast<const char*>(f.data()),8*N);
        return s;
    }
    void advance(const Layer& layer){
        if(bad) return;
        core.start();
        core.insert(rows);
        core.insert(layer);
        bad=core.bad;
        if(bad) rows.clear();
        else rows=core.output();
    }
};
struct Mask {
    string t;
    int k,L;
    Mask(const string& proto,int k):k(k){
        assert(k>=5);
        for(int i=5;i<k;++i) t+=proto.substr(0,w);
        t+=proto;
        L=int(t.size())-1;
        assert(L/w==k && t[0]=='A' && t[L]!='.');
    }
    int level(int i)const { return min(i/w,k-i/w); }
    int col(int i,int g)const {
        return (g-level(i))*dim + 2*(i%w)+(2*(i/w)>k);
    }
    vector<Layer> build()const {
        vector<Layer> layers(1+k/2);
        vector<unsigned char> occ(L+1);
        for(int h=1;h<=L;++h) {
            // Add the ordinary incidence lists for h and h+w, before sorting into groups.
            fill(occ.begin(),occ.end(),0);
            int rhs=0;
            for(int d:{h,h+w}){
                int count=0;
                for(int a=0;a<=L-d;++a) if(t[a]!='.' && t[a]==t[a+d]){
                    ++count;
                    occ[a]^=1;
                    occ[a+d]^=1;
                }
                assert(count%2==0);
                rhs+=count/2;
            }
            Form row{};
            if(rhs%2) flip(row,C);
            int r=level(h);
            for(int a=0;a<=L;++a) if(occ[a]){
                assert(abs(level(a)-r)<=3);
                int j=col(a,max(7,r+3)); // five outer layers use a common frame
                assert(0<=j && j<C && !bit(row,j));
                flip(row,j);
            }
            layers[r].push_back(row);
        }
        for(auto& lay:layers) sort(lay.begin(),lay.end());
        return layers;
    }
};
// Symbolic elimination is done. Refine on each physical endpoint, and test
// its newly determined lag by direct signed integer addition, without Walsh sums.
struct Search {
    const Mask& m;
    int stop,maxSeen=-1;
    vector<int> signs;
    vector<Form> expr;
    Search(const Mask& m):m(m),stop(4*w),signs(m.L+1),expr(m.L+1) {
        assert(2*stop<m.L);
        for(int i=0;i<=m.L;++i) if(m.t[i]!='.' && min(i,m.L-i)<stop){
            int p=m.col(i,7);
            assert(0<=p && p<C);
            flip(expr[i],p);
            front.reduce(expr[i],true);
        }
        temp.start();
    }
    bool go(int d,int side=0){
        if(d==stop) return true;
        if(side==2){
            int h=m.L-d;
            int sum=0;
            for(int i=0;i<=d;++i) if(m.t[i]!='.' && m.t[i]==m.t[i+h]) {
                assert(signs[i] && signs[i+h]);
                sum+=signs[i]*signs[i+h];
            }
            maxSeen=max(maxSeen,d);
            if(sum) return false;
            return go(d+1);
        }
        int i=side==0?d:m.L-d;
        if(m.t[i]=='.') return go(d,side+1);
        auto x=expr[i];
        int p=temp.reduce(x,false);
        if(p==C || p<0){
            signs[i]=p==C?-1:1;
            return go(d,side+1);
        }
        temp.used[p]=true;
        temp.rows[p]=x;
        signs[i]=1;
        if(go(d,side+1)) return true;
        flip(temp.rows[p],C);
        signs[i]=-1;
        if(go(d,side+1)) return true;
        temp.used[p]=false;
        return false;
    }
};
void run(const string& label,const string& word,int k,int requested,int period){
    Mask mask(word,k);
    auto ls=mask.build();
    assert(ls.size()==12 && ls[5]==ls[6]);
    auto ext=Mask(word,k+6).build();
    auto copy=ls;
    copy.insert(copy.begin()+5,3,ls[5]);
    assert(copy==ext);
    State state;
    for(int r=k/2;r>=5;--r) state.advance(ls[r]);
    front.start();
    for(int r=4;r>=0;--r) front.insert(ls[r]);
    System backup=front;
    map<string,int> seen;
    vector<pair<int,int>> passed;
    int first=-1,repeat=-1;
    string target;
    for(int j=k;;j+=2){
        auto data=state.encode();
        if(j==requested) target=data;
        if(j==requested+period) assert(target==data);
        if(first<0) {
            auto rec=seen.emplace(data,j);
            if(!rec.second){
                first=rec.first->second;
                repeat=j;
            }
        }
        if(first>=0 && j>=requested+period) break;
        if(!backup.bad && !state.bad) {
            front=backup;
            front.insert(state.rows);
            if(!front.bad) {
                Search search(mask);
                if(search.go(0)){
                    cerr<<label<<" k="<<j<<" survivor at "<<4*w<<endl;
                    abort();
                }
                passed.emplace_back(j,search.maxSeen);
            }
        }
        state.advance(ls[5]);
        if(j>=20000) throw runtime_error("period guard");
    }
    cout<<label<<" "<<k<<" "<<first<<" "<<repeat-first<<" "<<passed.size();
    for(auto p:passed) cout<<" "<<p.first<<"/"<<p.second;
    cout<<endl;
}

int main(){
    string label,proto;
    int i,j,l,r;
    while(cin>>label>>w>>proto>>i>>j>>l>>r) {
        assert(0<w && w<=WIDTH);
        dim=2*w; C=8*dim; N=1+C/64;
        run(label,proto,22,i,j);
        run(label,proto,23,l,r);
    }
}
