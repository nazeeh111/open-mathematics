// Counts of binary inputs accepted by normalized two- and three-layer endings.
// A relaxation of possible last three matchings in an ascending sorter.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using U = std::uint64_t;
using Edge = std::pair<int,int>;
using Row = std::vector<Edge>;
using Vector = std::vector<int>;
constexpr int N = 18;
void require(bool ok) {
    if (!ok) throw std::runtime_error("ending count");
}
int pop(U z) {return __builtin_popcountll(z);}

int n;
int last_two, last_three;
U count_two, count_three, tight;
int reserved[N], lefts[N], rights[N], which[N], beginning[N];
U column[N];
int groups;
Row final_row, penultimate, prior;
Vector selected;

int run(int x, const Row& row) {
    for (auto [i,j] : row)
        if ((x >> i & 1) && !(x >> j & 1)) x ^= (1<<i) | (1<<j);
    return x;
}
bool sorted(int x) {
    return x == (1<<n) - (1<<(n-pop(x)));
}
void predecessors(const Row& row, int y, std::set<int>& words) {
    Vector stack{y};
    for (auto [i,j] : row) {
        int a = (y>>i)&1, b = (y>>j)&1;
        if (a > b) return;
        if (a < b) {
            auto k = stack.size();
            for (unsigned t = 0; t < k; ++t)
                stack.push_back(stack[t] ^ (1<<i) ^ (1<<j));
        }
    }
    for (int x : stack) {
        require(run(x,row)==y);
        words.insert(x);
    }
}

// Each bit position represents one word sorted by the last two rows.
// A forbidden orientation clears its valid bit. Otherwise a 01 on
// the new pair contributes one to the four-bit exponent at that word.
struct Contribution {
    U valid, a=0, b=0, c=0, d=0;
    Contribution append(int i,int j) const {
        U newly = ~column[i] & column[j], second = a & newly, third = b & second;
        return {valid & ~(column[i] & ~column[j]), a ^ newly, b ^ second,
                c ^ third, d ^ (c & third)};
    }
    int sum() const {
        int result=0;
        for(U m=valid;m;m&=m-1) {
            U bit=m&-m;
            int e=!!(bit&a) + 2*!!(bit&b) + 4*!!(bit&c) + 8*!!(bit&d);
            result+=1<<e;
        }
        return result;
    }
};

void finish(Contribution v) {
    ++count_three;
    int score=v.sum();
    if (n<=7) {
        int count=0;
        for(int x=0;x<(1<<n);x++) {
            int y=run(run(run(x,prior),penultimate),final_row);
            count+=sorted(y);
        }
        require(count==score);
    }
    if (score > last_three) {
        last_three = score;
        tight = 0;
    }
    if (score==last_three) ++tight;
}

// Process blocks of interchangeable inputs to the last two layers.
// The unprocessed ports are a prefix of each group. Enumerate how many
// are matched to each later group and how many point each way.
void extend(int g, int h, Contribution v) {
    if (g==groups) { finish(v);return; }
    if (!reserved[g] || h>=groups || lefts[h]>rights[g]+1) {
        extend(g+1,g+2,v);
        return;
    }
    int cap=std::min(reserved[g],reserved[h]);
    for(int m=0;m<=cap;m++) {
        int reverse=lefts[h]<=rights[g] ? m:0;
        for(int flip=0;flip<=reverse;flip++) {
            Contribution z=v;
            for(int k=0;k<m;k++){
                int a=reserved[g]-1, b=reserved[h]-1;
                a=which[a+beginning[g]];b=which[b+beginning[h]];
                if(k<flip)std::swap(a,b);
                z=z.append(a,b);
                prior.emplace_back(a,b);
                --reserved[g];--reserved[h];
            }
            extend(g,h+1,z);
            for(int k=0;k<m;k++)prior.pop_back();
            reserved[g]+=m;reserved[h]+=m;
        }
    }
}

void build(const Vector& blocks, const Vector& link) {
    ++count_two;
    Vector starts{0};
    for(int x:blocks)starts.push_back(starts.back()+x);
    final_row.clear();penultimate.clear();
    Vector order;
    groups=0;
    // Both members of an E edge can be exchanged before E. The idle
    // ports of a single final block are also interchangeable.
    auto group=[&](int first,int last,Vector p) {
        beginning[groups]=order.size();
        reserved[groups]=p.size();
        lefts[groups]=first;rights[groups]=last;
        order.insert(order.end(),p.begin(),p.end());++groups;
    };
    for(int i=0;i<int(blocks.size());i++){
        if(blocks[i]==2)final_row.emplace_back(starts[i],starts[i]+1);
        int l=i?link[i-1]:0, r=i<int(link.size())?link[i]:0;
        int idle=blocks[i]-l-r;
        if(idle>0) {
            Vector p;
            for(int j=0;j<idle;j++)p.push_back(starts[i]+l+j);
            group(i,i,p);
        }
        for(int j=0;j<r;j++){
            int a=starts[i]+blocks[i]-r+j,b=starts[i+1]+j;
            penultimate.emplace_back(a,b);group(i,i+1,{a,b});
        }
    }
    require(int(order.size())==n);
    for(int i=0;i<n;i++) {
        require(std::count(order.begin(),order.end(),i)==1);
        which[i]=order[i];
    }
    std::set<int> mids,success;
    for(int k=0;k<=n;k++)predecessors(final_row,(1<<n)-(1<<k),mids);
    for(int x:mids)predecessors(penultimate,x,success);
    selected.assign(success.begin(),success.end());
    require(selected.size()<64);
    if(n<=10)for(int x=0;x<1<<n;x++)
        require(success.count(x)==sorted(run(run(x,penultimate),final_row)));
    for(int i=0;i<n;i++){
        column[i]=0;
        for(int j=0;j<int(selected.size());j++) column[i]|=U((selected[j]>>i)&1)<<j;
    }
    last_two=std::max(last_two,int(selected.size()));
    extend(0,1,{(U(1)<<selected.size())-1});
}
// Test saturation only on the full path, including both links incident
// to each block. Each block may have one or two positions.
bool maximal(const Vector& sizes, const Vector& links) {
    require(links.size()+1 == sizes.size());
    bool previous = false;
    for (unsigned i=0; i<sizes.size(); ++i) {
        int in = i ? links[i-1] : 0;
        int out = i<links.size() ? links[i] : 0;
        int free = sizes[i]-in-out;
        require(free>=0);
        if (previous && free) return false;
        previous = free!=0;
    }
    return true;
}

void rows(Vector& sizes, Vector& link, int remain, int free) {
    if (!remain) {
        if (maximal(sizes,link)) build(sizes,link);
        return;
    }
    for (int b=1; b<=std::min(2,remain); ++b) {
        if (b==1 && !sizes.empty() && sizes.back()==1) continue;
        sizes.push_back(b);
        if (sizes.size()==1) rows(sizes,link,remain-b,b);
        else for (int m=0; m<=std::min(free,b); ++m) {
            link.push_back(m);
            rows(sizes,link,remain-b,b-m);
            link.pop_back();
        }
        sizes.pop_back();
    }
}
// Independent small test. No quotient of ports and no saturation here.
// All ascending triples satisfying the consecutive-block conditions.
void generate(int mask, Row& sequence, std::vector<Row>& options) {
    if (!mask) {
        options.push_back(sequence);
        return;
    }
    int i = __builtin_ctz(mask);
    mask -= 1<<i;
    generate(mask, sequence, options);
    for (int bits = mask; bits; bits &= bits-1) {
        int j = __builtin_ctz(bits);
        sequence.emplace_back(i,j);
        generate(mask ^ (1<<j), sequence, options);
        sequence.pop_back();
    }
}

void small() {
    Row empty;
    std::vector<Row> options;
    generate((1<<n)-1, empty, options);
    int direct_two = 0, direct_three = 0;
    for (const auto& f : options) {
        bool adjacent = true;
        Vector block(n,1);
        for (auto [i,j] : f) {
            adjacent &= j==i+1;
            block[j]=0;
        }
        if (!adjacent) continue;
        for (int i=1; i<n; ++i) block[i]+=block[i-1];
        for (const auto& e : options) {
            bool linked = true;
            Vector lo=block, hi=block;
            for (auto [i,j] : e) {
                linked &= block[j]==block[i]+1;
                lo[j]=block[i];
                hi[i]=block[j];
            }
            if (!linked) continue;
            Vector accept(1<<n);
            int total=0;
            for (int x=0; x<(1<<n); ++x)
                total += accept[x] = sorted(run(run(x,e),f));
            direct_two=std::max(direct_two,total);
            for (const auto& g : options) {
                bool nearby=true;
                for (auto [i,j] : g) nearby &= lo[j]<=hi[i]+1;
                if (!nearby) continue;
                total=0;
                for (int x=0; x<(1<<n); ++x) total+=accept[run(x,g)];
                direct_three=std::max(direct_three,total);
            }
        }
    }
    require(direct_two<=last_two && direct_three<=last_three);
    std::cout<<"direct "<<n<<' '<<direct_two<<' '<<direct_three<<std::endl;
}

void examples() {
    Row e={{0,1},{2,3},{4,5},{6,7},{8,9},{10,11},{12,13},{14,15},{16,17}};
    Row f={{1,2},{3,4},{5,6},{7,8},{9,10},{11,12},{13,14},{15,16}};
    Row g={{1,3},{0,5},{2,7},{4,9},{6,11},{8,13},{10,15},{12,17},{14,16}};
    int two=0, three=0;
    for (int x=0; x<(1<<n); ++x) {
        two+=sorted(run(run(x,e),f));
        three+=sorted(run(run(run(x,g),e),f));
    }
    require(two==60 && three==280);
}
} // namespace

int main() {
    require(maximal({1,2,2,2},{1,0,2}));
    require(!maximal({1,2,2,2},{1,0,1}));
    for(n=1;n<=N;n++){
        count_two=count_three=tight=0;
        last_two=last_three=0;
        Vector a,b;
        rows(a,b,n,0);
        if (n<=7) small();
        if (n==18) examples();
        std::cout<<"total "<<n<<' '<<count_two<<' '<<count_three<<' '<<last_two<<' '
                 <<last_three<<' '<<tight<<std::endl;
    }
    return 0;
}
