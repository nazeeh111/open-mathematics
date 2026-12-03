// Exact axis-81 search at n=164. The generic two-factor and exceptional
// full triangular systems are derived in half_reflection.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif
using U = __uint128_t;
using W = uint64_t;
constexpr U J = (U(1) << 82) - 1;
constexpr W M = (W(1) << 41) - 1;
#ifdef REPEATING_HALF
constexpr bool repeating = true;
#else
constexpr bool repeating = false;
#endif
static U hex(const std::string &s) {
  if (s.empty() || s.size() > 21)
    throw std::runtime_error("invalid mask");
  U value = 0;
  for (char c : s) {
    int d = c >= '0' && c <= '9'   ? c - '0'
            : c >= 'a' && c <= 'f' ? c - 'a' + 10
                                   : -1;
    if (d < 0)
      throw std::runtime_error("invalid mask digit");
    value = 16 * value + d;
  }
  if (value >> 82)
    throw std::runtime_error("mask beyond width 82");
  return value;
}
static W rev41(W x) {
#if defined(__clang__)
  return __builtin_bitreverse64(x) >> 23;
#else
  W y = 0;
  for (unsigned i = 0; i < 41; ++i)
    y = (y << 1) | ((x >> i) & 1);
  return y;
#endif
}
static U polynomial_product(W a, W b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
  return U(vmull_p64(a, b));
#else
  U v = 0;
  while (b) {
    v ^= U(a) << __builtin_ctzll(b);
    b &= b - 1;
  }
  return v;
#endif
}
static W tail(W b, W v) {
  W br = rev41(b) ^ (repeating ? M : 0), vr = rev41(v);
  U diagonal = polynomial_product(b, v) ^ polynomial_product(br, vr);
  U cross = polynomial_product(b, vr) ^ polynomial_product(br, v);
  W circ = (W(diagonal) ^ (W(cross >> 41))) & M;
  if (repeating)
    return circ ^ (__builtin_parityll(v) ? M : 0);
  v ^= v << 1;
  v ^= v << 2;
  v ^= v << 4;
  v ^= v << 8;
  v ^= v << 16;
  v ^= v << 32;
  return (circ ^ v) & M;
}
// Exceptional gcd. Solve all 82 triangular positions with X_0 fixed to zero.
static bool feasible(U b) {
  U q = (b ^ (b << 1)) & J;
  U vars[82], def[82];
  unsigned dim = 0;
  U mon = 1, mult = q;
  for (int k = 1; k < 82; k++) {
    mon <<= 1;
    mult <<= 1;
    if (b & mon) {
      unsigned pivot = dim;
      for (unsigned j = 0; j < dim; j++)
        if (def[j] & mon) {
          pivot = j;
          break;
        }
      if (pivot < dim) {
        U pv = vars[pivot], pd = def[pivot];
        for (unsigned j = pivot + 1; j < dim; j++)
          if (def[j] & mon) {
            vars[j] ^= pv;
            def[j] ^= pd;
          }
        --dim;
        vars[pivot] = vars[dim];
        def[pivot] = def[dim];
      }
      vars[dim] = mon;
      def[dim] = mult;
      ++dim;
    } else
      for (unsigned j = 0; j < dim; j++)
        if (def[j] & mon) {
          vars[j] |= mon;
          def[j] ^= mult;
        }
  }
  W piv[41] = {};
  unsigned rank = 0;
  for (unsigned j = 0; j < dim; j++) {
    W v = W(vars[j]) ^ rev41(W(vars[j] >> 41));
    W z = tail(W(b) & M, v & M);
    while (z) {
      int k = 63 - __builtin_clzll(z);
      if (!piv[k]) {
        piv[k] = z;
        ++rank;
        break;
      }
      z ^= piv[k];
    }
  }
  if (repeating)
    return rank < dim;
  W target = 0x5555555555555555ull & M;
  while (target) {
    int k = 63 - __builtin_clzll(target);
    if (!piv[k])
      return false;
    target ^= piv[k];
  }
  return true;
}

static U rem(U x, U f) {
  int d =
      f >> 64 ? 127 - __builtin_clzll(W(f >> 64)) : 63 - __builtin_clzll(W(f));
  while (x >> d) {
    int k = x >> 64 ? 127 - __builtin_clzll(W(x >> 64))
                    : 63 - __builtin_clzll(W(x));
    x ^= f << (k - d);
  }
  return x;
}
constexpr int width = 5;
constexpr int size = 1 << width;
struct Block {
  uint8_t correct[size], residual[size], kernel[width], count;
} maps[size][size];
// Each table solves t -> (q*t mod z^5) + (selector intersect t).
// correct maps to a particular lift, residual records the unsolved syndrome.
static void init() {
  for (unsigned q = 1; q < size; q += 2)
    for (unsigned selector = 0; selector < size; selector++) {
      Block &m = maps[q][selector];
      unsigned pv[width] = {}, pc[width] = {};
      for (unsigned i = 0; i < width; i++) {
        unsigned corr = 1u << i,
                 w = ((q << i) & (size - 1)) ^ (corr & selector);
        for (int k = width - 1; k >= 0; k--)
          if ((w >> k) & 1) {
            if (!pv[k]) {
              pv[k] = w;
              pc[k] = corr;
              break;
            }
            w ^= pv[k];
            corr ^= pc[k];
          }
        if (!w)
          m.kernel[m.count++] = corr;
      }
      for (unsigned d = 0; d < size; d++) {
        unsigned v = d, x = 0;
        for (int k = width - 1; k >= 0; k--)
          if (v >> k & 1) {
            v ^= pv[k];
            x ^= pc[k];
          }
        m.correct[d] = x;
        m.residual[d] = v;
      }
    }
}

struct Info {
  U ext, other;
  std::array<W, 11> V;
};
using Table = std::array<W, 13>;
static Table prepare(U b, const Info &ff, bool origin) {
  Table out{};
  U q0 = (b ^ (b << 1)), q = repeating ? b : q0 ^ (U(origin) << 82);
  out[0] = W(rem(q, ff.ext));
  out[1] = W(rem(q, ff.other));
  W br = W(b >> 41);
  for (int i = 0; i < 11; i++) {
    W v = ff.V[i];
    out[i + 2] = (W(polynomial_product(W(q0) & M, v)) ^ (br & v)) & M;
  }
  return out;
}
// Usual gcd: solve the first 41 positions, then intersect the remaining
// equations with the ten-dimensional family for V=X+X^*.
static bool solve(U B, const Table &C) {
  if (C[0] == 0 || C[1] == 0)
    return feasible(B);
  W b = W(B) & M, br = W(B >> 41);
  W q0 = b ^ (b << 1);
  W q1 = br ^ (br << 1) ^ (b >> 40);
  W q = (b ^ (b << 1)) & M;
  W xs[41], def[41], delta[size]{};
  unsigned nvar = 0;
  for (unsigned x = 1; x < size; x++)
    delta[x] = delta[x & (x - 1)] ^ (q << __builtin_ctz(x));
  int k = 1;
  for (; k + width <= 41; k += width) {
    auto &m = maps[unsigned(q) & (size - 1)][unsigned(b >> k) & (size - 1)];
    W pv[width], pd[width];
    unsigned pr[width] = {};
    unsigned n = 0;
    for (unsigned j = 0; j < nvar; j++) {
      const unsigned d = unsigned(def[j]) & (size - 1), x = m.correct[d];
      W v = xs[j] ^ (W(x) << k), f = (def[j] ^ delta[x]) >> width;
      unsigned r = m.residual[d];
      while (r) {
        unsigned z = __builtin_ctz(r);
        if (!pr[z]) {
          pr[z] = r;
          pv[z] = v;
          pd[z] = f;
          break;
        }
        r ^= pr[z];
        v ^= pv[z];
        f ^= pd[z];
      }
      if (!r) {
        xs[n] = v;
        def[n] = f;
        ++n;
      }
    }
    for (unsigned j = 0; j < m.count; j++) {
      unsigned x = m.kernel[j];
      xs[n] = W(x) << k;
      def[n] = delta[x] >> width;
      ++n;
    }
    nvar = n;
  }
  for (; k < 41; k++) {
    bool free = bool((b >> k) & 1);
    unsigned n = 0;
    W pvar = 0, pdef = 0;
    for (unsigned j = 0; j < nvar; j++) {
      W v = xs[j], f = def[j];
      if (f & 1) {
        if (free) {
          if (!pvar) {
            pvar = v;
            pdef = f;
            continue;
          }
          v ^= pvar;
          f ^= pdef;
        } else {
          v ^= W(1) << k;
          f ^= q;
        }
      }
      xs[n] = v;
      def[n] = f >> 1;
      ++n;
    }
    if (free) {
      xs[n] = W(1) << k;
      def[n] = q >> 1;
      ++n;
    }
    nvar = n;
  }
  W piv[41] = {};
  auto insert = [&](W z, bool allow) {
    while (z) {
      int k = 63 - __builtin_clzll(z);
      if (!piv[k]) {
        if (allow)
          piv[k] = z;
        return false;
      }
      z ^= piv[k];
    }
    return true;
  };
  // For repeating halves X=0 yields the regular default partner. A
  // nonzero partner difference exists iff one column is dependent.
  for (int i = repeating ? 0 : 1; i < 11; i++)
    if (insert(C[i + 2], true) && repeating)
      return true;
  for (unsigned i = 0; i < nvar; i++) {
    W x = xs[i], xr = rev41(x);
    W h = W(polynomial_product(q0 & M, x) >> 41) ^
          W(polynomial_product(q1 & M, x)) ^ W(polynomial_product(q0 & M, xr)) ^
          (br & xr);
    if (insert(h & M, true) && repeating)
      return true;
  }
  return !repeating && insert(C[2], false);
}
int main(int argc, char **argv) {
  init();
  if (argc != 3)
    return 2;
  const auto a = std::stoul(argv[1]), e = std::stoul(argv[2]);
  if (a >= e || e > (1u << 30))
    return 2;
  std::string t;
  if (!(std::cin >> t))
    return 2;
  U b = hex(t);
  std::array<U, 30> ds;
  for (auto &v : ds) {
    if (!(std::cin >> t))
      return 2;
    v = hex(t);
  }
  if (std::cin >> t)
    return 2;
  U f = 0x1b4e5b, g = 0x17ce7d;
  auto admissible = [&](U divisor) {
    if (rem(repeating ? b : b ^ (b << 1) ^ (U(1) << 82), divisor))
      return false;
    for (U step : ds)
      if (rem(repeating ? step : step ^ (step << 1), divisor))
        return false;
    return true;
  };
  if (!admissible(f))
    std::swap(f, g);
  if (!admissible(f))
    return 2;
  U D = 0, div = (U(1) << 82) | 1;
  while (div >> 20) {
    int k = div >> 64 ? 127 - __builtin_clzll(W(div >> 64))
                      : 63 - __builtin_clzll(W(div));
    div ^= f << (k - 20);
    D ^= U(1) << (k - 20);
  }
  if (div)
    std::abort();
  Info ff{polynomial_product(W(f), W(f)), g};
  ff.V[0] = M;
  for (int i = 0; i < 10; i++)
    ff.V[i + 1] =
        rev41(W(polynomial_product(W(D), W(1) << i | W(1) << (19 - i))) & M);
  Table C = prepare(b, ff, true);
  std::array<Table, 30> tables;
  for (int k = 0; k < 30; k++) {
    tables[k] = prepare(ds[k], ff, false);
  }
  auto flip = [&](unsigned k) {
    b ^= ds[k];
    for (int j = 0; j < 13; j++)
      C[j] ^= tables[k][j];
  };
  for (unsigned c = a ^ (a >> 1); c; c &= c - 1)
    flip(__builtin_ctz(c));
  unsigned hits = 0;
  for (unsigned i = a; i < e; i++) {
    if (i > a)
      flip(__builtin_ctz(i));
    if (solve(b, C)) {
      ++hits;
      std::cout << i << " " << W(b >> 64) << " " << W(b) << "\n";
    }
  }
  std::cerr << a << " " << e << " " << hits << " feasible\n";
}
