/* Ordinary lag search. Each site has a sign bit and a
   disagreement bit. The opposite site gets the other disagreement bit.
   The endpoint swap is restored on output. Check all nonzero lags. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

static int n;
static unsigned long long leaves;
static int lag(uint32_t x, uint32_t d, int k) {
    uint32_t active = ~((d >> k) ^ d) & ((1u << (n-k)) - 1u);
    int opposite = __builtin_popcount(((x >> k) ^ x) & active);
    return __builtin_popcount(active) - 2*opposite;
}
static void row(uint32_t x) {
    for (int j=0; j<n; j++) putchar("+-"[(x >> j)&1u]);
}
static void recurse(int i, uint32_t x, uint32_t d) {
    if (2*i == n) {
        leaves++;
        for (int k=1; k<i; k++) if (lag(x, d, k)) return;
        row(x); putchar('\t'); row(x ^ d); putchar('\n');
        row(x ^ d); putchar('\t'); row(x); putchar('\n');
        return;
    }
    const int j=n-1-i;
    for (int l=0; l<2; l++) {
        uint32_t q=d | (1u << (l ? i : j));
        for (int a=0; a<2; a++) for (int b=0; b<2; b++) {
            uint32_t u=x | ((uint32_t)a << i) | ((uint32_t)b << j);
            if (!lag(u,q,j)) recurse(i+1,u,q);
        }
    }
}
int main(int argc, char **argv) {
    if (argc!=2 || (n=atoi(argv[1]))<2 || n>30 || n%2) return 2;
    recurse(1, 0, 1u << (n-1));
    fprintf(stderr, "Length %d, leaves before restoring swap %llu\n",n,leaves);
    return 0;
}
