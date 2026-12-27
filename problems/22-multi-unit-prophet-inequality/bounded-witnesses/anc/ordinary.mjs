/**
 * Direct check of the ratio intervals from the original i.i.d. model.
 * Inputs are input.txt and caps.txt. Trial probabilities are multiples of 1/S.
 * All rewards, schedule rates, and comparisons use integers. Array indices
 * and counts of states, horizons, and cuts are small numbers.
 *
 * Run with node anc/ordinary.mjs from the repository's article directory.
 */
import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"

const S = 10n ** 50n
const Q = 10n ** 40n
const T = 10n ** 20n
const choose = [[1n]]
for (let i = 1; i <= 42; i++) {
  const row = Array(i + 1).fill(1n)
  for (let j = 1; j < i; j++) row[j] = choose[i - 1][j - 1] + choose[i - 1][j]
  choose.push(row)
}

// The table specifies rewards in decreasing order. Raise the top ticket
// by S times the credit. This finite law is tested on its own merits.
function ordinaryLaw(credit, rows) {
  let previous = 1n
  const atoms = [[1n, rows[0][3] + S * credit]]
  for (const [, , end, reward] of rows) {
    atoms.push([end - previous, reward])
    previous = end
  }
  atoms.push([S - previous, 0n])
  return atoms
}

// At time t, v[j] is the online expectation times base^t. At an atom
// compare the two actual continuation rewards before taking expectations.
function rewards(k, n, base, atoms) {
  let v = Array(k + 1).fill(0n)
  let power = 1n
  for (let t = 1; t <= n; t++) {
    const next = Array(k + 1).fill(0n)
    for (const [tickets, reward] of atoms) {
      const gain = power * reward
      for (let j = 1; j <= k; j++) {
        const take = v[j - 1] + gain
        next[j] += tickets * (take > v[j] ? take : v[j])
      }
    }
    power *= base
    v = next
  }
  // After each reward level the expected number of unfilled slots
  // (scaled by base^n) is a binomial shortfall. Its decrease counts
  // the expected number of offers used at that level, also at ties.
  let total = 0n
  let previous = BigInt(k) * power
  let prophet = 0n
  for (let i = 0; i < atoms.length; i++) {
    const [tickets, reward] = atoms[i]
    assert(tickets > 0n && reward >= 0n && (!i || atoms[i - 1][1] >= reward))
    total += tickets
    let left = 0n
    for (let j = 0; j < k; j++) {
      left +=
        BigInt(k - j) *
        choose[n][j] *
        total ** BigInt(j) *
        (base - total) ** BigInt(n - j)
    }
    prophet += reward * (previous - left)
    previous = left
  }
  assert(total === base && previous === 0n && 0n < v[k] && v[k] <= prophet)
  return [v[k], prophet]
}

// An additional ordinary law targeted to the preceding infimum. The
// total extra reward mass is spread equally over the first count tickets.
// Multiply every reward by count so the entire calculation stays integral.
function smaller(k, n, credit, rows, target, den = 1n) {
  const cap = target ?? (
    k === 2
      ? n === 42
        ? 179n
        : (BigInt(n * n) + 9n) / 10n + 4n
      : k === 5
        ? 9n
        : 4n
  )
  const full = ordinaryLaw(credit, rows)
  const sum = full.reduce((v, [tickets, d]) => v + tickets * d, 0n)
  const available = cap * sum - den * S * rows[0][3]
  assert(available > 0n)
  const count = (den * credit * S * S + available - 1n) / available
  assert(0n < count && count < S)
  const atoms = []
  let start = 0n
  for (const [, , end, d] of [...rows, [null, null, S, 0n]]) {
    if (count > start) {
      const last = count < end ? count : end
      atoms.push([last - start, count * d + S * credit])
    }
    if (end > count) {
      atoms.push([end - (count > start ? count : start), count * d])
    }
    start = end
  }
  const total = atoms.reduce((v, [tickets, d]) => v + tickets * d, 0n)
  assert.equal(total, sum * count)
  assert(atoms.length <= rows.length + 2 && den * S * atoms[0][1] < cap * total)
  if (target !== undefined) assert(den * S * atoms[0][1] > (cap - 1n) * total)
  const [online, prophet] = rewards(k, n, S, atoms)
  return { cap, count, online, prophet }
}

// For each affine piece of coverage propagate its values at 0 and 1
// backwards through the whole decision graph. At (j,b) multiply by S^(j+b).
// The current contribution min(q,p/S) is constant for p <= cut, and q
// otherwise, on the interval immediately to the right of cut/S.
function line(k, n, powers, rates, cut) {
  const m = n - k
  const left = Array(m + 1).fill(0n)
  const right = Array(m + 1).fill(0n)
  for (let j = 1; j <= k; j++) {
    right[0] = BigInt(j) * powers[j]
    for (let b = 1; b <= m; b++) {
      const p = rates[(j - 1) * m + b - 1]
      const unit = powers[j + b - 1]
      left[b] = p * left[b] + (S - p) * left[b - 1] + (p <= cut ? p : 0n) * unit
      right[b] =
        p * right[b] + (S - p) * right[b - 1] + (p <= cut ? p : S) * unit
    }
  }
  return [left[m], right[m]]
}

// B is the expected capped binomial count. At q/S compute the two
// endpoints of its tangent multiplied by scale = S^n. The intercept
// is k times the probability of more than k successes, and the slope
// is n times the probability of fewer than k among the other n-1 trials.
function tangent(k, n, scale, q) {
  const p = S - q
  const last = p ** BigInt(n - k)
  let u = BigInt(k) * scale
  let v = 0n
  for (let i = 0; i < k; i++) {
    const w = last * q ** BigInt(i) * p ** BigInt(k - i - 1)
    u -= BigInt(k) * choose[n][i] * w * p
    v += BigInt(n) * choose[n - 1][i] * w * S
  }
  u -= BigInt(k) * choose[n][k] * last * q ** BigInt(k)
  return [u, u + v]
}

// Search independently of the law's knots. By concavity of B, the
// tangent at zero has minimum intercept and the tangent at one has
// minimum right endpoint. Acceptance always requires both comparisons.
function certify(k, n, scale, low, A, B, strict = false) {
  const missed = (x, y) => strict ? x >= y : x > y
  let l = 0n
  let r = S
  while (l <= r) {
    const x = (l + r) / 2n
    const [u, v] = tangent(k, n, scale, x)
    if (missed(low * u, A * Q)) r = x - 1n
    else if (missed(low * v, B * Q)) l = x + 1n
    else return true
  }
  return false
}

// The cap permits the correction fee*(B*q - 1)/S. Test all affine
// pieces against the preceding UPPER bracket. Neither the tangent points
// used by the other verifier nor any ratio transcript is read here.
function critical(bounds, pairs) {
  const data = readFileSync(new URL("./caps.txt", import.meta.url), "ascii")
    .trim()
    .split(/\r?\n/)
    .map((s) => s.trim().split(/\s+/).map(BigInt))
  let start = 0
  let previous = 0n
  const printed = new Map([
    ["2 42", 17720721503552507981750n],
    ["5 29", 794868810369912068248n],
    ["7 21", 333418241534215376073n],
  ])
  const expected = Array.from(pairs.keys())
  for (const key of expected) {
    const header = data[start++]
    const [a, b, J, fee, first, credit] = header
    assert.equal(a + " " + b, key)
    assert(header.length === 6 && J > T && fee > 0n && credit > 0n)
    assert(first > 0n && first < S)
    if (printed.has(key)) assert.equal(J, printed.get(key))
    if (a === 2n) {
      assert(J > previous + 1n)
      previous = J
    }
    const k = Number(a), n = Number(b)
    const low = bounds.get(k + " " + (n - 1))
    const size = k * (n - k)
    const rows = data.slice(start, start + size)
    start += size
    assert(rows.length === size && rows.every((r) => r.length === 4))
    const rate = Array(size).fill(0n)
    let last = 0n, at = 0n
    for (const [id, p, t, d] of rows) {
      assert(rate[id] === 0n && last < p && p < S)
      assert(at < t && t < S && d > 0n)
      rate[id] = p
      last = p
      at = t
    }
    const powers = [1n]
    for (let i = 0; i < n; i++) powers.push(S * powers[i])
    const scale = powers[n]
    const factor = (low + 1n) * S * T
    let fails = false
    for (const cut of [0n, ...rate]) {
      const [x, y] = line(k, n, powers, rate, cut)
      if (cut === 0n) assert(y * Q < (low + 1n) * b * scale)
      const A = (x * S + fee * scale) * T
      const B = y * S * T - fee * scale * (J - T)
      assert(certify(k, n, scale, factor, A, B, true))
      if (!fails && !certify(k, n, scale, factor, A, B - fee * scale)) {
        fails = true
      }
    }
    assert(fails)
    // Strictly below the higher cap and strictly above the lower one.
    const { count, online, prophet } = smaller(k, n, credit, rows, J + 1n, T)
    assert(Q * online < low * prophet)
    console.log(
      "Critical", key, J.toString(), count.toString(), (Q * online / prophet).toString(),
    )
  }
  assert(start === data.length && expected.length === 41)
}

function checkRecord(k, n, credit, rows) {
  const rate = Array(rows.length).fill(0n)
  for (const [id, p] of rows) {
    assert(rate[id] === 0n && p > 0n && p < S)
    rate[id] = p
  }
  const powers = [1n]
  for (let i = 0; i < n; i++) powers.push(S * powers[i])
  const scale = powers[n]
  const [a, b] = line(k, n, powers, rate, 0n)
  assert.equal(a, 0n)
  const low = (Q * b) / (BigInt(n) * scale)
  assert(low > 0n && low < Q)
  // Raising this lower guarantee by one unit fails at the right derivative at zero.
  assert((low + 1n) * BigInt(n) * scale > Q * b)
  const cuts = new Set([0n, ...rate])
  for (const cut of cuts) {
    const [A, B] = line(k, n, powers, rate, cut)
    assert(
      certify(k, n, scale, low, A, B),
      "failed lower bound for " + [k, n, cut],
    )
  }
  const [online, prophet] = rewards(k, n, S, ordinaryLaw(credit, rows))
  assert(Q * online < (low + 1n) * prophet, "failed upper bound for " + [k, n])
  // The same law fails if we lower that upper endpoint by one unit.
  assert(Q * online > low * prophet)
  return [low, cuts.size]
}

function controls() {
  const atoms = [
    [1n, 2n],
    [1n, 1n],
    [1n, 0n],
  ]
  for (const [n, a, b] of [
    [4, 117n, 125n],
    [5, 16n, 17n],
  ]) {
    const [x, y] = rewards(2, n, 3n, atoms)
    assert.equal(x * b, y * a)
  }
  // q is below the capped count 2q-q^2 in the interior only.
  assert(!certify(1, 2, S * S, Q, 0n, S * S))
}

function main() {
  controls()
  const archive = new URL("./input.txt", import.meta.url)
  const sibling = new URL("../../adjacent-optimizers/anc/input.txt", import.meta.url)
  const input = readFileSync(existsSync(archive) ? archive : sibling, "ascii")
  const data = input
    .trim()
    .split(/\r?\n/)
    .map((s) => s.trim().split(/\s+/).map(BigInt))
  const expected = new Set(["5 28", "5 29", "7 20", "7 21"])
  for (let n = 3; n <= 42; n++) expected.add("2 " + n)
  const bounds = new Map()
  const offers = new Map()
  let start = 0
  let pieces = 0
  while (start < data.length) {
    const header = data[start++]
    const [k0, n0, unit, credit] = header
    const key = k0 + " " + n0
    assert(
      expected.delete(key) && header.length === 4 && unit === S && credit > 0n,
    )
    const k = Number(k0),
      n = Number(n0)
    const size = k * (n - k)
    const rows = data.slice(start, start + size)
    start += size
    assert(rows.length === size && rows.every((r) => r.length === 4))
    const [low, count] = checkRecord(k, n, credit, rows)
    if ((k === 2 && n >= 4) || (k === 5 && n === 29) || (k === 7 && n === 21)) {
      offers.set(key, smaller(k, n, credit, rows))
    }
    if (key === "2 42") {
      const test = smaller(k, n, credit, rows, 178n)
      assert(test.online * 10n ** 9n > test.prophet * 843760578n)
    }
    if (key === "2 41") assert((low + 1n) * 10n ** 9n < 843760076n * Q)
    bounds.set(key, low)
    pieces += count
    console.log(key, low.toString(), (low + 1n).toString())
  }
  assert.equal(expected.size, 0)
  let pairs = 0
  for (const [key, low] of bounds) {
    const [k, n] = key.split(" ").map(Number)
    const prior = bounds.get(k + " " + (n - 1))
    if (prior !== undefined) {
      assert(prior > low + 1n)
      const { cap, count, online, prophet } = offers.get(key)
      assert(Q * online < prior * prophet)
      console.log(
        "Witness", key, cap.toString(), count.toString(),
        ((Q * online) / prophet).toString(),
      )
      pairs++
    }
  }
  assert.equal(pairs, 41)
  assert.equal(pairs, offers.size)
  assert.equal(pieces, 2108)
  const drop = bounds.get("2 41") - bounds.get("2 42")
  console.log(
    "Difference at 41, in units of 10^-40",
    (drop - 1n).toString(),
    (drop + 1n).toString(),
  )
  console.log(
    bounds.size,
    "finite laws,",
    pieces,
    "affine cuts,",
    pairs,
    "strict comparisons",
  )
  console.log(
    "Rejected one false affine bound and two one-unit changes per entry",
  )
  console.log(
    "Uniform law on 0, 1, 2 with two choices at 4 and 5 draws gives 117/125 and 16/17",
  )
  critical(bounds, offers)
}
main()
