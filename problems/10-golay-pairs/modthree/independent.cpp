// Independent replay from the pinned mathematical statement and proof only.
// Enumerate largest delay first, collect all subsets, and choose actual
// permutations directly. No edge variables or graph relaxation. Solve necessary
// sign equations on honest paths, then add ordinary signed integers at every site.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <cstring>
#include <numeric>
#include <vector>
#include <cassert>
using namespace std;
constexpr int S=9, M=1<<S, L=5040;
using Paths=bitset<L>;
using Count=unsigned long long;
struct Bucket { int k; int x[128]; };
struct System {
    int pivot[7]{};
    Paths rhs[7];
    Paths active;
    void require(int mask, Paths b) {
        while(mask){
            const int i=__builtin_ctz(mask);
            if(!pivot[i]) { pivot[i]=mask; rhs[i]=b; return; }
            mask ^= pivot[i]; b ^= rhs[i];
        }
        active &= ~b;
    }
};
struct Replay {
    int n,s,d,p=0;
    int delays[S], w[7], sum[M], ways[M], representative[M], offset[4];
    array<int,7> order[L];
    Paths negative[M], allowed[64], labels;
    Bucket groups[M+1];
    Count lists=0, pairs=0, tested=0, singles=0, survives=0, paths=0, canonical=0;
    Count candidates=0, good=0, goodOrders=0, labeledGood=0;
    bool relax;
    Count cap;
    void (*inspect)(const Replay&)=nullptr;
    Replay(int n_, int s_, bool relax_, Count cap_) : n(n_),s(s_),d(s-2),relax(relax_),cap(cap_) {
        assert(s>=3 && s<=S && n>=s+1 && n%2==0 && n<=(1<<s));
        array<int,7> perm{};
        iota(perm.begin(),perm.begin()+d,0);
        do {
            order[p]=perm;
            labels.set(p);
            int pos[7];
            for(int j=0;j<d;++j) pos[perm[j]]=j;
            int violations=0;
            for(int j=1;j<d;++j) if(pos[j-1]>pos[j]) violations |= 1<<(j-1);
            for(int ties=0;ties<(1<<(d-1));++ties)
                if(!(violations&ties)) allowed[ties].set(p);
            for(int z=0;z<(1<<s);++z){
                // Traverse the actual R(+1) matrices. Only entry (0,1) is negative.
                int a=(z>>d)&1, neg=0;
                for(int j=0;j<=d;++j){
                    int b=(z>>(j==d? d+1:perm[j]))&1;
                    if(a==0 && b==1) neg^=1;
                    a=b;
                }
                negative[z].set(p,neg!=0);
            }
            ++p;
        } while(next_permutation(perm.begin(),perm.begin()+d));
        groups[M].k=0;
    }
    const Bucket& at(int t,int e) const {
        return groups[t<offset[e]?M:t-offset[e]];
    }
    bool check_all(int j,int h) const {
        // Changing edge rotations multiplies the term by the product
        // of the selected interior spins up to an entry-wise sign.
        // Enumerate every such product. Test *both* halves.
        for(int t=0;t<n;t++){
            int entries=0;
            for(int e=0;e<4;e++){
                const Bucket& g=at(t,e);
                int total=0;
                for(int i=0;i<g.k;i++){
                    const int x=g.x[i];
                    const bool minus=negative[x|(e<<d)][j] ^ __builtin_parity(x&h);
                    total += minus ? -1 : 1;
                }
                if(total%3!=0) ++entries;
            }
            if(entries!=1) return false;
        }
        return true;
    }
    void solve(int ties){
        System sys;
        sys.active=labels;
        for(int t=0;t<n/2;++t){
            int unit=0, twos=0, other=0;
            for(int e=0;e<4;e++){
                const int k=at(t,e).k;
                unit+=k==1; twos+=k==2; other+=k>2;
            }
            if(unit){
                for(int e=0;e<4;e++){
                    const Bucket& g=at(t,e);
                    const int t0=e<<d;
                    if(g.k==2 || g.k==3){
                        for(int i=1;i<g.k;++i){
                            Paths rhs=negative[t0|g.x[0]] ^ negative[t0|g.x[i]];
                            if(g.k==2) rhs.flip();
                            sys.require(g.x[0]^g.x[i],rhs);
                        }
                    }
                    if(!relax && g.k==4){
                        Paths rhs; int coeff=0;
                        for(int i=0;i<4;i++){
                            coeff^=g.x[i];
                            rhs^=negative[t0|g.x[i]];
                        }
                        sys.require(coeff,rhs);
                    }
                }
            } else if(!relax && twos && !other) {
                Paths rhs; int coeff=0;
                if(twos%2==0) rhs.flip();
                for(int e=0;e<4;++e){
                    const Bucket& g=at(t,e);
                    for(int i=0;i<g.k;i++){
                        coeff^=g.x[i];
                        rhs^=negative[(e<<d)|g.x[i]];
                    }
                }
                sys.require(coeff,rhs);
            }
            if(sys.active.none()) return;
        }
        ++survives;
        paths+=sys.active.count();
        sys.active &= allowed[ties];
        assert(sys.active.any());
        canonical+=sys.active.count();
        for(int j=0;j<p;++j) if(sys.active[j]){
            int wins=0;
            for(int h=0;h<(1<<d);++h){
                bool possible=true;
                for(int i=0;i<d;++i)
                    if(sys.pivot[i] && sys.rhs[i][j]!=__builtin_parity(h&sys.pivot[i])) {
                        possible=false; break;
                    }
                if(!possible) continue;
                ++candidates;
                if(!check_all(j,h)) continue;
                ++good; ++wins;
                int l=0;
                printf("hit %d %d",offset[1],offset[2]);
                for(int i=0;i<d;++i){
                    int u=order[j][i];
                    printf(" %d",w[u]);
                    l|=(1^((h>>u)&1))<<i;
                }
                printf(" %d\n",l);
            }
            if(wins){
                ++goodOrders;
                int waysForTies=1, run=1;
                for(int i=1;i<d;++i) {
                    if(w[i]==w[i-1]) waysForTies*=++run;
                    else run=1;
                }
                labeledGood+=(Count)waysForTies*wins;
            }
        }
    }
    void endpoints(int left, int right){
        ++tested;
        int ties=0,k=0;
        for(int i=0;i<s;++i) if(i!=left && i!=right){
            if(k>0 && w[k-1]==delays[i]) ties|=1<<(k-1);
            w[k++]=delays[i];
        }
        offset[0]=0; offset[1]=delays[left]; offset[2]=delays[right];
        offset[3]=offset[1]+offset[2];
        // Direct integer multiplicities, with no support recurrence.
        for(int t=0;t<n;t++) groups[t].k=0;
        sum[0]=0;
        for(int b=0;b<d;++b){
            int j=1<<b;
            for(int i=0;i<j;++i) sum[i+j]=sum[i]+w[b];
        }
        for(int i=0;i<(1<<d);++i){
            Bucket& g=groups[sum[i]];
            g.x[g.k++]=i;
        }
        for(int t=0;t<n/2;t++){
            int occupied=0;
            for(int e=0;e<4;++e) occupied+=at(t,e).k==1;
            if(occupied>1) return;
        }
        ++singles;
        if(inspect) inspect(*this);
        else solve(ties);
    }
    void leaf(){
        ++lists;
        assert(delays[0]>=1 && is_sorted(delays,delays+s));
        // At a site with exactly two subsets, they must agree at both
        // endpoints. Otherwise each lands alone in a different entry.
        memset(ways,0,n*sizeof(int));
        sum[0]=0;
        for(int b=0;b<s;++b){
            int j=1<<b;
            for(int i=0;i<j;++i) sum[i+j]=sum[i]+delays[b];
        }
        for(int i=0;i<(1<<s);i++){
            int t=sum[i];
            if(ways[t]==0) representative[t]=i;
            else if(ways[t]==1) representative[t]^=i;
            ++ways[t];
        }
        int forbidden=0;
        for(int t=0;t<n;t++){
            assert(ways[t]>0);
            if(ways[t]==2) forbidden|=representative[t];
        }
        for(int i=0;i<s;++i) if(!i||delays[i]>delays[i-1]){
            for(int j=i+1;j<s;++j) if(delays[j]>delays[j-1]){
                ++pairs;
                if(!(forbidden & ((1<<i)|(1<<j)))) endpoints(i,j);
            }
        }
    }
    void peel(int remaining,int count,int maximum){
        if(cap && lists>=cap) return;
        if(remaining<count) return; // Strictly positive delays.
        if(!count) { if(!remaining) leaf(); return; }
        // Largest weight w is at most 1 + (remaining - w) and at
        // least the average. The rest cannot exceed 2^(count-1)-1.
        int lo=max((remaining+count-1)/count,remaining+1-(1<<(count-1)));
        int hi=min(maximum,(remaining+1)/2);
        for(int w0=lo;w0<=hi;++w0){
            delays[count-1]=w0;
            peel(remaining-w0,count-1,w0);
        }
    }
    void run(){

        peel(n-1,s,n-1);
        printf("end %d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",
          n,s,lists,pairs,tested,singles,survives,paths,canonical,candidates,good,goodOrders,labeledGood);
        fflush(stdout);
    }
};
int main(int argc, char** argv){
    if(argc<3) return 2;
    int s=atoi(argv[1]);
    for(int i=2;i<argc;i++){
        int n=atoi(argv[i]);
        if(s<3||s>S||n<s+1||n>(1<<s)||n%2!=0) return 2;
        Replay job(n,s,false,0);
        job.run();
        fprintf(stderr,"%d cpu %.3f\n",n,double(clock())/CLOCKS_PER_SEC);
    }
    return ferror(stdout)?2:0;
}
