// Median selection after two sparse opening matchings. C++17.
// At each cut allow arbitrary reuse of all current values. Reimpose one
// disjoint layer only in the cases that survive this necessary condition.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using std::vector;
using Mask = std::uint64_t;
using Row = vector<std::pair<int,int>>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("layer test failed");
}

struct Column {
    Mask a, b;
    Column meet(Column x) const { return {a&x.a,b|x.b}; }
    Column join(Column x) const { return {a|x.a,b&x.b}; }
    bool operator==(Column x) const { return a==x.a && b==x.b; }
    bool operator<(Column x) const { return std::tie(b,a)<std::tie(x.b,x.a); }
};

// Bits of a mark ones on the lower level. Bits of b mark zeroes on
// the upper level. The two lists may be of different lengths.
struct Levels {
    vector<Column> leaves;
    int low, high;
};

Row read(const std::string& word) {
    Row matching;
    for (int i=0; i<int(word.size()); ++i) {
        int j=word[i]-'0';
        require(0<=j && j<int(word.size()) && word[j]=='0'+i);
        if (i<j) matching.emplace_back(i,j);
    }
    return matching;
}

std::string code(const Row& row) {
    std::string text="012345678";
    for (auto [i,j]:row) std::swap(text[i],text[j]);
    return text;
}

Levels project(int n, int rank, const vector<Row>& opening) {
    std::set<int> slice[2];
    for (int x=0; x<(1<<n); ++x) {
        int w=__builtin_popcount(unsigned(x))-(n-rank);
        if (w!=0 && w!=1) continue;
        int y=x;
        for (const auto& row:opening)
            for (auto [i,j]:row)
                if ((y>>i&1) && !(y>>j&1)) y^=(1<<i)|(1<<j);
        slice[w].insert(y);
    }
    Levels t{vector<Column>(n),int(slice[0].size()),int(slice[1].size())};
    require(t.low>0 && t.high>0 && std::max(t.low,t.high)<=64);
    for (int i=0; i<n; ++i) {
        Column& v=t.leaves[i];
        for (int x:slice[0]) v.a=(v.a<<1)|(x>>i&1);
        for (int x:slice[1]) v.b=(v.b<<1)|((x>>i&1)^1);
    }
    return t;
}

vector<Column> extend(const vector<Column>& old) {
    auto out=old;
    for (size_t i=0; i<old.size(); ++i)
        for (size_t j=0; j<i; ++j) {
            out.push_back(old[i].meet(old[j]));
            out.push_back(old[i].join(old[j]));
        }
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

// For a conjunction at the root, both arguments must accept the
// entire upper level. Record the errors of such arguments on the lower
// level. A subset is always as useful as a superset for a disjoint pair.
bool conjunction(const vector<Column>& table) {
    vector<Mask> family;
    auto add=[&](Mask errors) {
        if (!errors) return true;
        for (Mask seen:family) {
            if (!(errors&seen)) return true;
            if (!(seen&~errors)) return false;
        }
        auto larger=[&](Mask seen) { return !(errors&~seen); };
        family.erase(std::remove_if(family.begin(),family.end(),larger),
                     family.end());
        family.push_back(errors);
        return false;
    };
    for (size_t i=0; i<table.size(); ++i) {
        Column u=table[i];
        if (!u.b && add(u.a)) return true;
        for (size_t j=0; j<i; ++j) {
            Column v=table[j];
            if (u.b&v.b) continue;
            // With both b empty the meet suffices, since its error set
            // is contained in that of the join. Otherwise use the join.
            Mask e=(u.b|v.b)?(u.a|v.a):(u.a&v.a);
            if (add(e)) return true;
        }
    }
    return false;
}

int possible(vector<Column> columns, int depth) {
    require(2<=depth && depth<=4);
    for (int i=2; i<depth; ++i) columns=extend(columns);
    int value=conjunction(columns);
    for (auto& f:columns) std::swap(f.a,f.b);
    return value+2*conjunction(columns);
}

void generate(int free, Row& row, vector<Row>& all) {
    if (!free) { all.push_back(row); return; }
    int i=__builtin_ctz(unsigned(free));
    free^=1<<i;
    generate(free,row,all);
    for (int mask=free; mask; mask&=mask-1) {
        int j=__builtin_ctz(unsigned(mask));
        row.emplace_back(i,j);
        generate(free^(1<<j),row,all);
        row.pop_back();
    }
}

bool step(vector<Column>& values, const Row& row) {
    bool changes=true;
    for (auto [i,j]:row) {
        Column x=values[i],y=values[j],u=x.meet(y);
        if (u==x || u==y) changes=false;
        values[i]=u;
        values[j]=x.join(y);
    }
    return changes;
}

struct Counts {
    int all=0, active=0, pass=0;
};

struct Search {
    vector<Row> rows;
    std::array<Counts,5> counts{};
    Search() {
        Row temp;
        generate(511,temp,rows);
        require(rows.size()==2620);
    }
    void visit(const vector<Column>& entry, int depth,
               const std::string& history) {
        Counts& count=counts[depth];
        for (const Row& row:rows) {
            ++count.all;
            auto values=entry;
            // On the tested words an omitted gate is a fixed permutation.
            // Its deletion is covered by a smaller matching after relabeling.
            if (!step(values,row)) continue;
            ++count.active;
            int keep=possible(values,depth);
            if (!keep) continue;
            ++count.pass;
            std::string here=history+code(row);
            std::cout<<"survivor "<<depth<<" "<<here<<" "<<keep<<"\n";
            require(depth>2);
            visit(values,depth-1,here);
        }
    }
    void sparse(const std::string& name) {
        require(name.size()==18 && name.substr(0,9)=="103245678");
        auto levels=project(9,5,{read(name.substr(0,9)),read(name.substr(9))});
        visit(levels.leaves,4,name);
        std::cout<<"case "<<name<<" "<<levels.low<<" "<<levels.high;
        for (int k=4; k>=2; --k) {
            Counts s=counts[k];
            std::cout<<" "<<s.all<<" "<<s.active<<" "<<s.pass;
        }
        std::cout<<std::endl;
    }
};

void small() {
    // Width, one-based rank in increasing order, and remaining depth.
    const int tasks[][3]={{5,3,3},{6,5,2},{7,5,4},{8,5,4}};
    for (const auto& p:tasks) {
        int n=p[0],rank=p[1],depth=p[2];
        Row first;
        for (int j=1; j<n; j+=2) first.emplace_back(j-1,j);
        auto t=project(n,rank,{first});
        require(!possible(t.leaves,depth));
        std::cout<<"rank "<<n<<" "<<rank<<" "<<1+depth<<" "
                 <<t.low<<" "<<t.high<<"\n";
    }
    // Evaluate the actual seven-layer selector with three initial gates.
    // The encoding uses positions from zero, including fixed points.
    std::string text;
    vector<Row> opening;
    while (std::cin>>text) {
        require(text.size()==9);
        opening.push_back(read(text));
    }
    require(opening.size()==7 && opening.front().size()==3);
    for (int t=3; t<=5; ++t) {
        auto levels=project(9,5,vector<Row>(opening.begin(),opening.begin()+t));
        int test=possible(levels.leaves,7-t);
        require(test!=0);
        std::cout<<"positive "<<t<<" "<<test<<"\n";
    }
}
}

int main(int argc, char** argv) {
    require(argc==2);
    std::string key=argv[1];
    if (key=="small") small();
    else Search().sparse(key);
}
