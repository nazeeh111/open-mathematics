#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using U = __uint128_t;
using W = uint64_t;
constexpr U J = (U(1) << 82) - 1;
static int top(U x) {
  W h = x >> 64;
  return h ? 127 - __builtin_clzll(h) : 63 - __builtin_clzll((W)x);
}
static bool parity(U x) {
  return __builtin_parityll((W)x) ^ __builtin_parityll((W)(x >> 64));
}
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
#ifdef REPEATING_HALF
static W reverse41(W x) {
#if defined(__clang__)
  return __builtin_bitreverse64(x) >> 23;
#else
  W r = 0;
  for (int i = 0; i < 41; i++)
    r = 2 * r + ((x >> i) & 1);
  return r;
#endif
}
static bool feasible(U half) {
  // One occupied site per mirror pair in either end of each 82-site half.
  // Relabel the 82 variables by their occupied positions and test if a
  // homogeneous perturbation of the known normalized partition is possible.
  constexpr W mask = (W(1) << 41) - 1;
  W a = W(half) & mask, b = W(half >> 41);
  std::array<W, 9> blocks = {a, b, a, b};
  std::array<U, 82> piv{};
  unsigned rank = 0;
  for (int lag = 163; lag > 0; --lag) {
    int q = lag / 41, r = lag % 41;
    std::array<W, 4> inc{};
    for (int j = 0; j + q < 4; ++j) {
      W later = (blocks[j + q] >> r) | (blocks[j + q + 1] << (41 - r));
      W e = blocks[j] & later;
      inc[j] ^= e;
      inc[j + q] ^= (e << r) & mask;
      if (j + q + 1 < 4)
        inc[j + q + 1] ^= e >> (41 - r);
    }
    U row =
        U(inc[0] ^ reverse41(inc[1])) | (U(inc[2] ^ reverse41(inc[3])) << 41);
    row &= ~U(1);
    while (row) {
      int k = top(row);
      if (!piv[k]) {
        piv[k] = row;
        ++rank;
        break;
      }
      row ^= piv[k];
    }
    if (rank == 81)
      return false;
  }
  return true;
}
#else
static bool feasible(U b) {
  U other = J ^ b;
  std::array<U, 83> piv{};
  auto test = [&](U incidence, bool rhs) {
    U row = (incidence & ~U(1)) | U(rhs);
    while (row > 1) {
      int j = top(row);
      if (!piv[j]) {
        piv[j] = row;
        return true;
      }
      row ^= piv[j];
    }
    return row == 0;
  };
  for (int k = 1; k < 82; ++k) {
    U inner = (b & (b >> k)) | (other & (other >> k));
    U upper = b & (other >> (82 - k)); // starts of cross edges at lag 164-k
    U lower = b & (other << (82 - k)); // starts of cross edges at lag k
    if (!test(upper ^ (upper << (82 - k)), parity(upper)))
      return false;
    if (!test(inner ^ (inner << k) ^ lower ^ (lower >> (82 - k)),
              parity(inner) ^ parity(lower)))
      return false;
  }
  return true;
}
#endif
int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  const auto begin = std::stoul(argv[1]), end = std::stoul(argv[2]);
  if (begin >= end || end > (1u << 30))
    return 2;
  std::string token;
  if (!(std::cin >> token))
    return 2;
  U b = hex(token);
  std::array<U, 30> basis;
  for (auto &step : basis) {
    if (!(std::cin >> token))
      return 2;
    step = hex(token);
  }
  if (std::cin >> token)
    return 2;
  unsigned gray = begin ^ (begin >> 1);
  for (unsigned j = 0; j < 30; j++)
    if (gray >> j & 1)
      b ^= basis[j];
  unsigned hits = 0;
  for (unsigned i = begin; i < end; i++) {
    if (i != begin)
      b ^= basis[__builtin_ctz(i)];
    if (feasible(b)) {
      ++hits;
      std::cout << i << " " << (W)(b >> 64) << " " << (W)b << "\n";
    }
  }
  std::cerr << begin << " " << end << " " << hits << " feasible\n";
}
