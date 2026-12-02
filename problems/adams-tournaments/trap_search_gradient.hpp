// Derivatives of the simple-cycle polynomial in the directed arc indicators.
// Graph is an array of outgoing bit masks; Counts is a square integer array.
inline Counts cycle_gradient(const Graph& g, int n) {
    Counts gradient{};
    for(int root=0;root<n-2;++root) {
        int m=n-root-1;
        unsigned limit=1u<<m;
        std::vector<int64_t> prefix(limit*m), suffix(limit*m);
        unsigned fromRoot = g[root]>>(root+1);
        for(int j=0;j<m;++j)
            prefix[(1u<<j)*m+j]=(fromRoot>>j)&1u;
        for(unsigned used=1;used<limit;++used) {
            for(unsigned ends=used;ends;ends&=ends-1) {
                int j=first(ends);
                int64_t ways=prefix[used*m+j];
                unsigned next=(g[root+j+1]>>(root+1))&~used;
                while(next) {
                    int k=first(next);
                    prefix[(used|bit(k))*m+k]+=ways;
                    next&=next-1;
                }
            }
        }
        for(unsigned used=limit-1;used;--used) {
            bool canClose=(used&(used-1))!=0;
            for(unsigned ends=used;ends;ends&=ends-1) {
                int j=first(ends), v=root+j+1;
                int64_t pre=prefix[used*m+j];
                int64_t tail=0;
                if(canClose) {
                    gradient[v][root]+=pre;
                    tail=(g[v]>>root)&1u;
                }
                for(unsigned choices=(limit-1)^used;choices;choices&=choices-1) {
                    int k=first(choices), w=root+k+1;
                    auto continuations=suffix[(used|bit(k))*m+k];
                    gradient[v][w]+=pre*continuations;
                    if(g[v]&bit(w)) tail+=continuations;
                }
                suffix[used*m+j]=tail;
            }
        }
        for(int j=0;j<m;++j) gradient[root][root+j+1]+=suffix[bit(j)*m+j];
    }
    return gradient;
}
