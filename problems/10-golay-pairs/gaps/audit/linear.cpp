#include <vector>
#include <cstdint>
#include <algorithm>
// Low-column pivot elimination and right-to-left back substitution.
// Rows are physical site bits followed by a constant. Form basis vectors in place.
extern "C" int project(uint64_t* data, uint64_t* out, int m, int count, int nwords){
    std::vector<uint64_t*> piv(m,nullptr);
    for(int i=0;i<count;++i){
        uint64_t* row=data+i*nwords;
        for(int j=0;j<nwords;++j) {
            while(row[j]) {
                int v=64*j+__builtin_ctzll(row[j]);
                if(v==m) return -1;
                if(!piv[v]) { piv[v]=row; goto next; }
                for(int k=j;k<nwords;++k) row[k]^=piv[v][k];
            }
        }
        next:;
    }
    int dim=1;
    uint64_t* support=data+count*nwords;
    for(int v=m-1;v>=0;--v) {
        int j=v/64;
        uint64_t mask=uint64_t(1)<<(v%64);
        if(!piv[v]) {
            if (support[j]&mask) out[dim++*nwords+j]|=mask;
            continue;
        }
        for(int z=0;z<dim;++z) {
            uint64_t* vec=out+z*nwords;
            uint64_t x=0;
            for(int k=j;k<nwords;++k) x^=(vec[k]&piv[v][k]);
            if ((__builtin_parityll(x)!=0) != (z==0 && ((piv[v][m/64]>>(m%64))&1))) vec[j]|=mask;
        }
    }
    return dim;
}
