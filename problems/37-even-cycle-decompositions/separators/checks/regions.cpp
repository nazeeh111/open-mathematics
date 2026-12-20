#define CATALOGUE_LIBRARY
#include "../../checks/catalogue.cpp"
#include <sstream>
#include <tuple>

// For each degree histogram choose all labels of every degree, then expose
// a maximum-degree vertex by the labelled neighbour recurrence.
Mass total(Histogram h,int d,int n,int ends) {
    if(!d) { h[0]=n;return ends==0 ? labelled(h) : 0; }
    Mass out=0;
    for(int i=0;i<=n && d*i<=ends;++i) {
        h[d]=i;
        out+=choose(n,i)*total(h,d-1,n-i,ends-d*i);
    }
    return out;
}
int main() try {
    using K=tuple<char,int,int>;
    set<K> expected;
    for(auto [k,n,lo,hi] : vector<tuple<char,int,int,int>>{
        {'R',4,4,4},{'R',6,5,7},{'R',7,8,8},{'R',8,6,10},
        {'R',9,9,12},{'R',10,12,12},{'R',12,18,18}})
        for(int e=lo;e<=hi;e++)expected.insert({k,n,e});
    map<K,set<string>> code;
    map<K,Mass> count;
    string line;
    while(getline(cin,line)) {
        istringstream row(line);
        char k;int n,e;
        require(bool(row>>k>>n>>e),"block header");
        K key={k,n,e};
        require(expected.count(key),"wrong block");
        Graph g("D~{");
        g.n=n;fill(g.adj,g.adj+limit,0);
        int m=0;
        for(int i=0;i<n;i++) {
            Set x;
            require(bool(row>>x) && x<point(i),"bad row");
            m+=weight(x);
            for(Set z=x;z;z&=z-1)g.adj[first(z)]|=point(i);
            g.adj[i]|=x;
        }
        string more;
        require(!(row>>more) && m==e,"edge count");
        for(int i=0;i<n;i++)require(weight(g.adj[i])<=3,"degree");
        g.search(g.colours());
        require(code[key].insert(g.best).second,"repeated representative");
        require(g.automorphisms && factorial(n)%g.automorphisms==0,"automorphisms");
        count[key]+=factorial(n)/g.automorphisms;
    }
    require(cin.eof(),"input failure");
    for(auto [k,n,e]:expected) {
        K key={k,n,e};
        Mass want=total({},3,n,2*e);
        require(count[key]==want,"block coverage");
        cout<<k<<' '<<n<<' '<<e<<' '<<code[key].size()<<' '<<decimal(want)<<'\n';
    }
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
