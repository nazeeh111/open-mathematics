#include <metal_stdlib>
using namespace metal;
// A 73-bit coefficient block uses 64 low bits and nine high bits.
// The second component of a Pair starts at exponent 73.
typedef ulong2 B;
struct Pair {
  B a, b;
};
constant ulong M36 = (1ul << 36) - 1;
inline B ones() { return B(~0ul, 511ul); }
inline B left(B x, uint k) {
  if (k == 0)
    return x;
  if (k >= 64)
    return B(0ul, (x.x << (k - 64)) & 511ul);
  return B(x.x << k, ((x.x >> (64 - k)) | (x.y << k)) & 511ul);
}
inline B right(B x, uint k) {
  if (k == 0)
    return x;
  if (k >= 64)
    return B(x.y >> (k - 64), 0ul);
  return B((x.x >> k) | (x.y << (64 - k)), x.y >> k);
}
inline B rot(B x, uint k) { return left(x, k) | right(x, 73 - k); }
inline ulong shiftHigh(Pair x, uint k) {
  return (left(x.b, k) | right(x.a, 73 - k)).x;
}
inline uint parity(B x) {
  return (popcount(uint(x.x)) ^ popcount(uint(x.x >> 32)) ^
          popcount(uint(x.y))) &
         1;
}
inline ulong cumulative(ulong x) {
  x ^= x << 1;
  x ^= x << 2;
  x ^= x << 4;
  x ^= x << 8;
  x ^= x << 16;
  x ^= x << 32;
  return x;
}
inline ulong cl32(uint a, uint b) {
  ulong p = 0;
  while (b) {
    p ^= ulong(a) << ctz(b);
    b &= b - 1;
  }
  return p;
}
inline Pair mul73(B x, B y) {
  uint a = uint(x.x), b = uint(x.x >> 32), c = uint(x.y);
  uint d = uint(y.x), e = uint(y.x >> 32), f = uint(y.y);
  ulong p0 = cl32(a, d), p2 = cl32(b, e), p1 = cl32(a ^ b, d ^ e) ^ p0 ^ p2;
  ulong q0 = cl32(a, f) ^ cl32(d, c), q1 = cl32(b, f) ^ cl32(e, c);
  ulong lo = p0 ^ (p1 << 32), mid = (p1 >> 32) ^ p2 ^ q0 ^ (q1 << 32),
        hi = (q1 >> 32) ^ cl32(c, f);
  return {B(lo, mid & 511), B((mid >> 9) ^ (hi << 55), hi >> 9)};
}
inline Pair addp(Pair x, Pair y) { return {x.a ^ y.a, x.b ^ y.b}; }
inline Pair cyclic(Pair x, Pair y) {
  Pair lo = mul73(x.a, y.a), hi = mul73(x.b, y.b);
  Pair cross = addp(addp(lo, hi), mul73(x.a ^ x.b, y.a ^ y.b));
  return {lo.a ^ hi.a ^ cross.b, lo.b ^ hi.b ^ cross.a};
}
inline B mon(uint i) { return left(B(1ul, 0ul), i); }
inline uint top(ulong x) {
  return uint(x >> 32) ? 63 - clz(uint(x >> 32)) : 31 - clz(uint(x));
}
inline uint bottom(ulong x) {
  return uint(x) ? ctz(uint(x)) : 32 + ctz(uint(x >> 32));
}
inline ulong reflect36(ulong x) {
  return (ulong(reverse_bits(uint(x))) << 4) |
         (reverse_bits(uint(x >> 32)) >> 28);
}
// Low 36 independent coordinates of block two XOR block three of the defect.
inline ulong rhs(Pair s, Pair t) {
  Pair hi = mul73(s.b, t.b), lo = mul73(s.a, t.a);
  Pair mid = addp(addp(lo, hi), mul73(s.a ^ s.b, t.a ^ t.b));
  // R[2]^R[3], low 36 bits, including both cumulative intersections.
  return (hi.a.x ^ mid.b.x ^ hi.b.x ^
          cumulative((s.a.x & t.a.x) ^ (s.b.x & t.b.x)) ^
          (parity(s.a & t.a) ? ~0ul : 0ul)) &
         M36;
}
struct Out {
  uint dimension;
  uint candidates;
};
kernel void fold(device const B *table [[buffer(0)]],
                 constant ulong &begin [[buffer(1)]],
                 device Out *out [[buffer(2)]],
                 constant uint &maxDim [[buffer(3)]],
                 uint gid [[thread_position_in_grid]]) {
  ulong index = begin + gid;
  B d = ones(), iv = ones();
  for (uint q = 0; q < 4; q++) {
    ulong u = index + 255;
    index = u / 511;
    uint j = uint((u % 511 + 256) % 511);
    d ^= table[2 * (q * 511 + j)];
    iv ^= table[2 * (q * 511 + j) + 1];
  }
  B e = rot(iv, 72),
    low = mon(0) | left(B(reflect36((~d.x ^ 1ul) & M36), 0ul), 37);
  Pair s = {low, low ^ d};
  Pair raw = cyclic(s, mul73(iv, iv));
  Pair t = {right(raw.a, 1) | left(raw.b & mon(0), 72),
            right(raw.b, 1) | left(raw.a & mon(0), 72)};
  if (!(t.a.x & 1))
    t = addp(t, {ones(), ones()});
  Pair mprod = mul73(iv, e);
  B mult = mprod.a ^ mprod.b;
  ulong target = rhs(s, t);
  Pair f = mul73(s.a, mult), g = mul73(s.b, mult),
       walk = {f.a ^ g.b, f.b ^ g.a};
  // Update the high half of the cyclic product after each rotation.
  ulong highs[73];
  B series = mult;
  for (uint k = 0; k < 73; k++) {
    highs[k] = walk.b.x;
    B corr = (series.y & 256) ? d : B(0);
    walk = {left(walk.a, 1) ^ (walk.b.y >> 8 ? mon(0) : B(0)) ^ corr,
            left(walk.b, 1) ^ (walk.a.y >> 8 ? mon(0) : B(0)) ^ corr};
    series = rot(series, 1);
  }
  // Gaussian elimination over the binary field, recording source columns.
  ulong piv[36], label[36] = {}, ker[36], dlo[36], dtlo[36];
  uint dim = 0;
  for (uint i = 0; i < 36; i++) {
    uint a = i + 1, b = 72 - a;
    B delta = rot(mult, a), change = mon(a);
    if (a != b) {
      delta ^= rot(mult, b);
      change ^= mon(b);
    }
    bool fill = (delta.x & 1) != 0;
    if (fill)
      delta ^= ones();
    dlo[i] = change.x;
    dtlo[i] = delta.x;
    ulong col = highs[a] ^ shiftHigh(t, a) ^ rot(delta, a).x;
    if (a != b)
      col ^= highs[b] ^ shiftHigh(t, b) ^ rot(delta, b).x;
    if (fill)
      col ^= cumulative(d.x) ^ (parity(s.a) ? ~0ul : 0ul);
    col ^= cumulative(((d & delta) ^ (e & change)).x);
    if (parity((s.a & delta) ^ (t.a & change) ^ (change & delta)))
      col = ~col;
    col &= M36;
    ulong comb = 1ul << i;
    while (col) {
      uint j = top(col);
      if (!label[j]) {
        piv[j] = col;
        label[j] = comb;
        break;
      }
      col ^= piv[j];
      comb ^= label[j];
    }
    if (!col)
      ker[dim++] = comb;
  }
  ulong comb = 0;
  while (target) {
    uint j = top(target);
    if (!label[j]) {
      out[gid] = {dim + 64, 0};
      return;
    }
    target ^= piv[j];
    comb ^= label[j];
  }
  if (dim > maxDim) {
    out[gid] = {dim, 0xffffffffu};
    return;
  }
  ulong da = 0, db = 0;
  while (comb) {
    uint k = bottom(comb);
    da ^= dlo[k];
    db ^= dtlo[k];
    comb &= comb - 1;
  }
  ulong ga[10], gb[10];
  for (uint j = 0; j < dim; j++) {
    ulong x = ker[j], p = 0, q = 0;
    while (x) {
      uint k = bottom(x);
      p ^= dlo[k];
      q ^= dtlo[k];
      x &= x - 1;
    }
    ga[j] = p;
    gb[j] = q;
  }
  // On a cubic lift, check the first 36 ordinary coefficients. The host
  // restores candidate orbits and evaluates the complete ordinary product.
  uint keep = 0;
  for (uint j = 0; j < (1u << dim); j++) {
    if (j) {
      uint k = ctz(j);
      da ^= ga[k];
      db ^= gb[k];
    }
    ulong a = s.a.x ^ da, b = t.a.x ^ db;
    ulong mul =
        cl32(uint(a), uint(b)) ^
        ((cl32(uint(a >> 32), uint(b)) ^ cl32(uint(b >> 32), uint(a))) << 32);
    if (!((mul ^ cumulative(a & b)) & M36))
      keep++;
  }
  out[gid] = {dim, keep};
}
