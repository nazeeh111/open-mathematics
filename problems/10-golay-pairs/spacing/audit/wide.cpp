#define WIDE_TEST
#include "orbit.cpp"
// This is a separate arithmetic test, without the support restrictions.
using Column=bitset<384>;
struct Rank {
    Column piv[384];
    int rank=0;
    void add(Column c) {
        for(int i=0;i<384;i++) if(c[i]) {
            if(piv[i][i]) c^=piv[i];
            else {piv[i]=c; rank++; return;}
        }
    }
};
void compare_norm(int n,int h,int r) {
    Norm N(n,h,r);
    Column modulus(1);
    int high=0;
    for(int a=1;a<=2*r;a++) {
        modulus^=modulus<<h;
        Rank packed,ordinary,joint;
        int width=deg(h,a);
        for(int d=1;d<n;d++) {
            Column c,k;
            c.set(n-1+d); c.set(n-1-d);
            for(int j=n-1+d;j>=a*h;j--) if(c[j]) c^=modulus<<(j-a*h);
            for(int i=0;i<width;i++) k[i]=(N.term[d]>>i)&1;
            packed.add(k);
            ordinary.add(c);
            joint.add(c|(k<<240));
        }
        assert(packed.rank==width-1);
        assert(joint.rank==ordinary.rank && packed.rank==ordinary.rank);
        high=joint.rank;
    }
    printf("n=%d h=%d powers=1..%d equal kernels for all lag words, largest rank=%d\n",n,h,2*r,high);
}
int main() {
    compare_norm(10,3,2);
    compare_norm(170,6,16);
    compare_norm(170,7,13);
    for(int h=7;h<=16;h++) compare_norm(170,h,(85+h-1)/h+1);
    // Substitute z^scale separately translated in each row. The result has
    // zero positive lag defect, although the long mirror condition is absent.
    int positive=0,negative=0;
    for(auto [p,q] : {Solution(65,146),Solution(1911,10376)}) {
        int top[2]={31-__builtin_clz(p),31-__builtin_clz(q)};
        for(int scale=1;max(top[0],top[1])*scale<170;scale++)
            for(int i:{0,1,31,62,63,64,65,127,128,169-top[0]*scale})
                for(int j:{0,1,31,62,63,64,65,127,128,169-top[1]*scale}) {
                    if(i+top[0]*scale>=170 || j+top[1]*scale>=170) continue;
                    Pair v;
                    bool ref[2][170]{};
                    for(int k=0;k<26;k++) {
                        if((p>>k)&1) {v.flip(0,i+k*scale); ref[0][i+k*scale]=true;}
                        if((q>>k)&1) {v.flip(1,j+k*scale); ref[1][j+k*scale]=true;}
                    }
                    for(int flip:{-1,0,63,64,127,128,169}) {
                        if(flip>=0) {v.flip(1,flip); ref[1][flip]^=1;}
                        bool ok=true;
                        for(int d=1;d<170;d++) {
                            int val=0;
                            for(int s=0;s+d<170;s++)
                                val+=ref[0][s]*ref[0][s+d]+ref[1][s]*ref[1][s+d];
                            if(val%2) {ok=false; break;}
                        }
                        assert(v.ordinary(170)==ok);
                        if(flip<0) {assert(ok); positive++;}
                        if(!ok) negative++;
                        if(flip>=0) {v.flip(1,flip); ref[1][flip]^=1;}
                    }
                }
    }
    printf("170-site lag checks on %d translated true controls and %d flips, %d negatives\n",
           positive,6*positive,negative);
}
