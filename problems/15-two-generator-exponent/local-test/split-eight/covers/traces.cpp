// Evaluate an ordered tensor trace on 82-bit projected vectors. Rows are
// returned as two uint64_t words each. This routine performs no elimination.
#include <cstdint>
extern "C" void trace82(const uint64_t* proj, const int32_t* seq, int len, uint64_t* t) {
    uint64_t l=0,h=0;
    for(int i=0;i<len;++i) {
        auto v=proj+2*seq[i];
        uint64_t a=l,b=h;
        while(a){unsigned j=__builtin_ctzll(a);t[2*j]^=v[0];t[2*j+1]^=v[1];a&=a-1;}
        while(b){unsigned j=64+__builtin_ctzll(b);t[2*j]^=v[0];t[2*j+1]^=v[1];b&=b-1;}
        l^=v[0];h^=v[1];
    }
}
extern "C" void form82(const uint64_t* u, int n, const uint64_t* coeff, uint64_t* out) {
    // Multiply the symmetric input by the projected basis-change matrix.
    // The encoding stores n diagonals followed by its off-diagonal triangle.
    uint64_t v[192]={};
    for(int j=0;j<n;++j){
        if((coeff[j/64]>>(j%64))&1){v[2*j]^=u[2*j];v[2*j+1]^=u[2*j+1];}
        for(int i=0;i<j;++i){
            int id=n+j*(j-1)/2+i;
            if(!((coeff[id/64]>>(id%64))&1)) continue;
            v[2*j]^=u[2*i];v[2*j+1]^=u[2*i+1];
            v[2*i]^=u[2*j];v[2*i+1]^=u[2*j+1];
        }
    }
    for(int i=0;i<n;++i){
        uint64_t a=u[2*i],b=u[2*i+1];
        while(a){unsigned j=__builtin_ctzll(a);out[2*j]^=v[2*i];out[2*j+1]^=v[2*i+1];a&=a-1;}
        while(b){unsigned j=64+__builtin_ctzll(b);out[2*j]^=v[2*i];out[2*j+1]^=v[2*i+1];b&=b-1;}
    }
}
extern "C" void action82(const uint64_t* u,const uint64_t* coeff,uint64_t* out) {
    uint64_t v[164]={};
    int n=0;
    for(int i=0;i<82;++i) for(int j=i;j<82;++j,++n){
        if(!((coeff[n/64]>>(n%64))&1))continue;
        v[2*i]^=u[2*j];v[2*i+1]^=u[2*j+1];
        if(i!=j){v[2*j]^=u[2*i];v[2*j+1]^=u[2*i+1];}
    }
    for(int i=0;i<82;++i){
        uint64_t a=u[2*i],b=u[2*i+1];
        while(a){unsigned j=__builtin_ctzll(a);out[2*j]^=v[2*i];out[2*j+1]^=v[2*i+1];a&=a-1;}
        while(b){unsigned j=64+__builtin_ctzll(b);out[2*j]^=v[2*i];out[2*j+1]^=v[2*i+1];b&=b-1;}
    }
}
