#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
int main(void) {
  uint32_t fields[3]; assert(fread(fields, 4, 3, stdin)==3);
  size_t n=fields[0], w=fields[1], l=fields[2];
  unsigned char *hit = malloc(l*l);
  uint16_t *rows = malloc(n*w*2);
  long long *cert=calloc(w,sizeof(long long));
  assert(hit && rows && cert);
  assert(fread(hit, 1, l*l, stdin)==l*l);
  assert(fread(rows, 2, n*w, stdin)==n*w && fgetc(stdin)==EOF);
  for(size_t i=0; i<n*w; ++i) assert(rows[i]<l);
  for(size_t r=0;r<n;++r) {
    uint16_t* x=rows+w*r;
    for(size_t s=0;s<r;++s) {
      uint16_t *y=rows+w*s;
      size_t k=0;
      while(k<w && hit[(size_t)x[k]*l + y[k]]) ++k;
      if(k==w) {fprintf(stderr,"conflict at %zu %zu\n",s,r);return 1;}
      ++cert[k];
    }
  }
  for(size_t k=0; k<w; ++k) printf("%lld ",cert[k]);
  puts("");
  free(cert);free(rows);free(hit);
  return 0;
}
