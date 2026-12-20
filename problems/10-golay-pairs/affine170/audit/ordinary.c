/* Independent verifier of the small-period system, using ordinary binary polynomial products.
   cc -O2 -std=c11 -Wall -Wextra -pedantic ordinary.c -o ordinary
   ./ordinary 3 17 all           # unfiltered and filtered checks
   ./ordinary 3 25 counts        # count allowed folds and exact lifts
   ./ordinary 3 5 controls       # include h=1 and B=0
   ./ordinary 19 25 filtered     # expensive, intentionally separate
   Optional 4th argument caps CPU seconds for a trial.
   No code or lookup table from the main program is linked.
*/
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
enum {
    Q = 25, H = 63, N = 2*Q*H, PWORDS = (N+63)/64, E = 22*Q,
    W = 5, HALF = 1 << (Q/2), GROUP = 8, PIECES = (Q-1)/GROUP
};
typedef struct { u64 word[PWORDS]; } Poly;
typedef struct { u64 word[W]; } Row;
typedef struct { unsigned count, last, survivors; u64 sum; } Audit;
static int q, h, m, n, c, pw, rows, at[E], active, nw;
static unsigned char allowed[HALF];
static Row coefficient[Q][E], table[PIECES][1<<GROUP][E];
static double limit;
static void budget(void) {
    if (limit > 0 && (double)clock()/CLOCKS_PER_SEC > limit) {
        fputs("Incomplete run, requested CPU limit reached.\n", stderr);
        exit(3);
    }
}
static unsigned reversed(unsigned x) {
    unsigned y=0;
    for (int j=0;j<q;j++) { y=(y<<1)|(x&1); x>>=1; }
    return y;
}
static int degree(u64 x) { assert(x); return 63-__builtin_clzll(x); }
/* Extended Euclidean algorithm over F_2[z], not pair enumeration. */
static unsigned inverse(unsigned x) {
    u64 modulus=(UINT64_C(1)<<q)|1, a=x, b=modulus, s=1, t=0;
    while (a>1) {
        int d=degree(a)-degree(b);
        if (d<0) {
            u64 tmp=a; a=b; b=tmp;
            tmp=s; s=t; t=tmp; d=-d;
        }
        a ^= b<<d;
        s ^= t<<d;
    }
    if (!a) return 0;
    while (degree(s)>=q) s ^= modulus<<(degree(s)-q);
    return (unsigned)s;
}
static unsigned folds(void) {
    unsigned mid=1u<<(q/2), count=0;
    memset(allowed,0,sizeof allowed);
    for (unsigned low=0;low<mid;low++) {
        unsigned x=mid|low|reversed(low), inv=inverse(x);
        if (!inv) continue;
        unsigned y=(inv>>1)|((inv&1u)<<(q-1)); /* times z^{-1} */
        assert(y==reversed(y) && (y&mid));
        if (x==y) continue;
        unsigned f=(x^y)&(mid-1);
        assert(f);
        if (!allowed[f]) { allowed[f]=1; count++; }
    }
    return count;
}
static void put(Poly *p,int i) {
    assert(0<=i && i<n);
    p->word[i/64] ^= UINT64_C(1)<<(i%64);
}
static int bit(const Poly *p,int i) {
    return (int)((p->word[i/64]>>(i%64))&1);
}
/* Ordinary product by z^k, retaining the low pw words. Allows x==y. */
static void add_shift(Poly *x,const Poly *y,int k) {
    int a=k/64, b=k%64;
    if (b) {
        for (int i=pw-1;i>a;i--)
            x->word[i] ^= (y->word[i-a]<<b) | (y->word[i-a-1]>>(64-b));
        if (a<pw) x->word[a] ^= y->word[0]<<b;
    } else {
        for (int i=pw-1;i>=a;i--) x->word[i] ^= y->word[i-a];
    }
}
static void both(Poly *x,const Poly *y) {
    for (int i=0;i<pw;i++) x->word[i] ^= y->word[i];
}
/* Selector made from mirror pairs. p=0 is the origin; p>0 sets one
   lower-half S bit or one independent deviation bit at a time. */
static Poly selector(int p) {
    Poly s={{0}};
    for (int i=0;i<=c;i++) {
        int b=(i==0 || i==p);
        int r=i%q;
        if (r>q/2) r=q-1-r;
        int d=(i==c || (p>c && p-c-1==r));
        put(&s,b ? i : n-1-i);
        if (i<c) put(&s,(b^d) ? m+i : m-1-i);
    }
    return s;
}
/* Build (1+z^(2q))(S*T + J*(S intersection T) + t) directly.
   For a fixed A and T=S+A, the expression before adding t is additive
   in S. The constant column alone receives t. J is a prefix sum,
   evaluated by successive doublings, with no cyclic coefficient wrap. */
static Poly defect(const Poly *s,const Poly *a,int constant) {
    Poly t=*s, result={{0}};
    both(&t,a);
    for (int i=0;i<pw;i++) result.word[i]=s->word[i]&t.word[i];
    for (int k=1;k<n;k*=2) add_shift(&result,&result,k);
    if (constant) put(&result,n-1);
    for (int i=0;i<pw;i++) {
        u64 x=s->word[i];
        while (x) {
            add_shift(&result,&t,64*i+__builtin_ctzll(x));
            x &= x-1;
        }
    }
    add_shift(&result,&result,2*q);
    return result;
}
static void interval(int lo,int hi,int odd) {
    for (int i=lo;i<=hi;i++) if (!odd || i%2) {
        assert(i>=0 && i<n && rows<E);
        at[rows++]=i;
    }
}
static void matrix(void) {
    m=q*h; n=m*2; c=m/2; pw=(n+63)/64;
    rows=0;
    if (h<13) interval(0,n-1,0);
    else {
        interval(0,4*q,0);
        interval(c-4*q,c+4*q,1);
        interval(m-4*q,m+4*q,0);
    }
    Poly origin=selector(0), aa[Q]={{{0}}};
    put(&aa[0],c); put(&aa[0],c+m);
    for (int j=1;j<q;j++) {
        aa[j]=aa[0];
        for (int block=0;block<n;block+=2*q) {
            put(&aa[j],block+j);
            put(&aa[j],block+2*q-1-j);
        }
    }
    active=0;
    memset(coefficient,0,sizeof coefficient);
    /* Try every selector variable even for long lengths. Delete a column
       only if all its entries vanish identically in the B coefficients. */
    for (int p=0;p<=c+q/2;p++) {
        Poly s=selector(p);
        if (p) both(&s,&origin);
        int col=p ? active : W*64-1, used=0;
        assert(!p || col<W*64-1);
        Poly base=defect(&s,&aa[0],p==0);
        for (int j=0;j<q;j++) {
            Poly v=base;
            if (j) { v=defect(&s,&aa[j],p==0); both(&v,&base); }
            for (int r=0;r<rows;r++) if (bit(&v,at[r])) {
                coefficient[j][r].word[col/64] |= UINT64_C(1)<<(col%64);
                used=1;
            }
        }
        if (p && used) active++;
    }
    nw=active/64+1;
    if (nw<W) for (int j=0;j<q;j++) for (int r=0;r<rows;r++)
        coefficient[j][r].word[nw-1] |= coefficient[j][r].word[W-1];
    /* Tables address 8-bit chunks in natural order. No Gray path. */
    for (int k=0;k*GROUP<q-1;k++) {
        int span=q-1-k*GROUP;
        if (span>GROUP) span=GROUP;
        for (int r=0;r<rows;r++)
            table[k][0][r]=(k==0) ? coefficient[0][r] : (Row){{0}};
        for (int x=1;x<(1<<span);x++) {
            int j=degree((unsigned)x);
            for (int r=0;r<rows;r++) for (int w=0;w<nw;w++)
                table[k][x][r].word[w]=table[k][x-(1<<j)][r].word[w]
                    ^ coefficient[k*GROUP+j+1][r].word[w];
        }
    }
}
/* Minimum-index pivots, with the highest bit of the last limb as RHS. */
static unsigned contradiction(unsigned code) {
    Row pivot[64*W];
    u64 used[W]={0};
    const Row *a=table[0][code&255], *b=table[1][(code>>8)&255],
        *d=table[2][code>>16];
    for (int r=0;r<rows;r++) {
        Row x;
        for (int w=0;w<nw;w++)
            x.word[w]=a[r].word[w] ^ b[r].word[w] ^ d[r].word[w];
        for (int w=0;w<nw;w++) {
            while (x.word[w]) {
                u64 t=x.word[w];
                if (w==nw-1 && t==(UINT64_C(1)<<63)) return (unsigned)r+1;
                int j=64*w+__builtin_ctzll(t);
                u64 low=t&-t;
                if (!(used[w]&low)) {
                    used[w]|=low;
                    for (int l=w;l<nw;l++) pivot[j].word[l]=x.word[l];
                    goto next;
                }
                for (int l=w;l<nw;l++) x.word[l]^=pivot[j].word[l];
            }
        }
        next: ;
    }
    return 0;
}
static void record(Audit *audit,unsigned pos) {
    audit->count++;
    if (pos>audit->last) audit->last=pos;
    if (pos==0) audit->survivors++;
    audit->sum+=pos;
}
static void report(char kind,Audit a) {
    printf("%c %d %d %u %d %d %" PRIu64 " %u %u\n",
           kind,q,h,a.count,active,rows,a.sum,a.last,a.survivors);
    fflush(stdout);
}
static int run(int all,int controls,unsigned lifts) {
    Audit broad={0}, filtered={0};
    unsigned half=1u<<(q/2), mask=half-1;
    matrix();
    if (all) {
        for (unsigned i=controls ? 0u : 1u;i<(1u<<(q-1));i++) {
            unsigned x=i<<1, f=(x^reversed(x))&mask;
            unsigned pos=contradiction(i);
            record(&broad,pos);
            if (allowed[f]) record(&filtered,pos);
            if (controls) printf("trial %d %d %u %d %u\n",q,h,i,allowed[f],pos);
            if (!pos && !controls) printf("survivor %d %d %u\n",q,h,i);
            if (!(i%2048)) budget();
        }
        report('p',broad);
    } else {
        /* For each fold, enumerate B_1,...,B_{floor(q/2)} freely.
           The other bits of the first half follow by reflection. */
        for (unsigned f=1;f<half;f++) if (allowed[f]) {
            for (unsigned low=0;low<half;low++) {
                unsigned x=(low<<1)|reversed((f^(low<<1))&mask);
                assert(((x^reversed(x))&mask)==f);
                unsigned pos=contradiction(x>>1);
                record(&filtered,pos);
                if (!pos) printf("survivor %d %d %u\n",q,h,x>>1);
            }
            if (q==25 && h>=61) {
                printf("stop %d %d %u %u %" PRIu64 " %u %u\n",q,h,f,filtered.count,filtered.sum,filtered.last,filtered.survivors);
                fflush(stdout);
            }
            budget();
        }
    }
    assert(filtered.count==lifts);
    report('f',filtered);
    budget();
    return !controls && (filtered.survivors || (all && broad.survivors));
}
int main(int argc,char **argv) {
    if (argc!=4 && argc!=5) return 2;
    int lo=atoi(argv[1]), hi=atoi(argv[2]);
    int counts=!strcmp(argv[3],"counts"), controls=!strcmp(argv[3],"controls");
    int all=controls || !strcmp(argv[3],"all");
    if (!all && !counts && strcmp(argv[3],"filtered")) return 2;
    if (lo<3 || hi>Q || lo>hi || !(lo%2) || !(hi%2)) return 2;
    if (argc==5) limit=atof(argv[4]);
    int failed=0;
    for (q=lo;q<=hi;q+=2) {
        unsigned a=folds(), lifts=a<<(q/2);
        printf("folds %d %u %u\n",q,a,lifts);
        if (counts) continue;
        if (controls) {
            for (h=1;h<=3;h+=2) failed |= run(all,controls,lifts);
        } else {
            const int hh[]={3,5,7,9,11,61,63};
            for (unsigned i=0;i<sizeof hh/sizeof hh[0];i++) {
                h=hh[i];
                failed |= run(all,controls,lifts);
            }
        }
    }
    return failed || ferror(stdout) || fflush(stdout);
}
