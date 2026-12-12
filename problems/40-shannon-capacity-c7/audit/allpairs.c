/* Independently check every unordered product pair, using the first
   separating column. For side codes we compare the actual occupied cells
   of translated binary cubes. For the top level we receive a relation. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
#include <string.h>
#ifdef NDEBUG
#error "The checker requires assertions."
#endif

enum { WORDS = (16807 + 63) / 64 };

static unsigned char meets(const uint64_t *a, const uint64_t *b) {
  for (size_t i = 0; i < WORDS; ++i)
    if (a[i] & b[i]) return 1;
  return 0;
}

int main(int argc, char **argv) {
  int cubes = argc == 2 && strcmp(argv[1], "--cubes") == 0;
  assert(argc == 1 || cubes);
  uint32_t fields[3];
  assert(fread(fields, 4, 3, stdin) == 3);
  size_t n = fields[0], w = fields[1], l = fields[2];
  assert(n && w && l && l <= 65536 && n <= SIZE_MAX / w / 2);
  assert(l <= SIZE_MAX / l && l <= SIZE_MAX / WORDS / 8);
  unsigned char *hit = malloc(l*l);
  uint16_t *rows = malloc(n*w*2);
  long long *cert = calloc(w, sizeof(*cert));
  uint64_t *sets = NULL;
  assert(hit && rows && cert);
  if (cubes) {
    sets = malloc(l*WORDS*8);
    assert(sets && fread(sets, 8, l*WORDS, stdin) == l*WORDS);
    memset(hit, 2, l*l);
  } else {
    assert(fread(hit, 1, l*l, stdin) == l*l);
  }
  assert(fread(rows, 2, n*w, stdin) == n*w && fgetc(stdin) == EOF);
  for (size_t i = 0; i < n*w; ++i) assert(rows[i] < l);
  for (size_t r = 0; r < n; ++r) {
    const uint16_t *x = rows+w*r;
    for (size_t s = 0; s < r; ++s) {
      const uint16_t *y = rows+w*s;
      size_t k = 0;
      for (; k < w; ++k) {
        size_t a = x[k], b = y[k];
        unsigned char v = hit[a*l+b];
        if (v == 2) {
          assert(cubes);
          v = meets(sets+a*WORDS, sets+b*WORDS);
          hit[a*l+b] = hit[b*l+a] = v;
        }
        if (!v) break;
      }
      if (k == w) {
        fprintf(stderr, "conflict at %zu %zu\n", s, r);
        return 1;
      }
      ++cert[k];
    }
  }
  for (size_t k = 0; k < w; ++k) printf("%lld ", cert[k]);
  puts("");
  free(sets); free(cert); free(rows); free(hit);
  return 0;
}
