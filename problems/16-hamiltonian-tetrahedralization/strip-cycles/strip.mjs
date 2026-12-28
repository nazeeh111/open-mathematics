// Integer constructions for Long strips on the boundary of a three-polytope.
// node strip.mjs --hard --pairwise       Construct and check all examples.
// node strip.mjs --emit polygon-cycle    Write one integer JSON certificate.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

const argv = process.argv.slice(2),
  emit = argv.includes('--emit') ? argv[argv.indexOf('--emit') + 1] : ''
if (argv.includes('--emit') && !emit) throw Error('expected --emit NAME')

const sign = (x) => (x < 0n ? -1 : x > 0n ? 1 : 0)
const key = (s) => [...s].sort((a, b) => a - b).join(',')
const edgeKey = ([a, b]) => (a < b ? a + ',' + b : b + ',' + a)
const sameEdge = (e, f) => edgeKey(e) === edgeKey(f)
const edges = ([a, b, c]) => [
  [a, b],
  [b, c],
  [c, a],
]
const sub = (a, b) => a.map((v, i) => v - b[i])
const cross = ([x, y, z], [u, v, w]) => [y * w - z * v, z * u - x * w, x * v - y * u]
const dot = ([x, y, z], [u, v, w]) => x * u + y * v + z * w
const detFor = (P) => (i, j, k, l) =>
  dot(cross(sub(P[j], P[i]), sub(P[k], P[i])), sub(P[l], P[i]))
const span = (n, f) => Array.from({ length: n }, (_, i) => f(i))
const big = (P) => P.map((p) => p.map(BigInt))
const staircase = (a, b, X, s, t) => {
  assert(t > s + 1)
  const side = (p) => span(t - s - 1, (i) => [p, X[s + i], X[s + i + 1], X[t]])
  return [...side(a), ...side(b).reverse()]
}
function boundary({ D, a, b, d, X, z = null }) {
  const F = D.slice()
  if (d === null) F.push([a, b, X[1]])
  for (let i = d === null ? 1 : 0; i + 1 < X.length; i++)
    for (const p of [a, b])
      F.push([z !== null && p === a && i < X.length - 2 ? z : p, X[i], X[i + 1]])
  if (z !== null) F.push([a, z, X[1]], [a, z, X.at(-2)])
  return F
}
// Geometry check independent of the sweep. Check each supporting plane, volume,
// boundary chain in vertex labels, and every selected path contact.
function certify(P, F, C, strict = true) {
  const det = detFor(P),
    bd = new Map(),
    seen = new Set()
  let hull = 0n,
    total = 0n,
    weak = 0
  function add(s, z) {
    let inv = 0
    for (let i = 0; i < s.length; i++)
      for (let j = i + 1; j < s.length; j++) if (s[i] > s[j]) inv++
    const k = key(s),
      [p, n] = bd.get(k) ?? [0, 0]
    bd.set(k, [p + (inv % 2 ? -z : z), n + 1])
  }
  assert.equal(F.length, 2 * P.length - 4)
  assert.equal(new Set(F.flat()).size, P.length)
  const strictVertices = new Set(),
    polygon = new Map()
  for (const [a, b, c] of F) {
    const normal = cross(sub(P[b], P[a]), sub(P[c], P[a]))
    let side = 0
    const face = [a, b, c]
    for (let i = 0; i < P.length; i++)
      if (i !== a && i !== b && i !== c) {
        const s = sign(dot(normal, sub(P[i], P[a])))
        if (s === 0) {
          assert(!strict, 'non-strict support ' + [a, b, c] + ' at ' + i)
          weak++
          face.push(i)
        } else {
          if (!side) side = s
          assert.equal(side, s, 'wrong support ' + [a, b, c] + ' at ' + i)
        }
      }
    assert(side)
    if (face.length === 3) {
      for (const v of face) strictVertices.add(v)
    } else {
      // The only polygonal faces in these examples are quadrilaterals.
      assert.equal(face.length, 4)
      const k = key(face)
      if (!polygon.has(k)) polygon.set(k, [])
      polygon.get(k).push([a, b, c])
    }
    const v = det(a, b, c, 0)
    hull += v * BigInt(side)
    // Tetrahedron [a,b,c,v] exposes -[a,b,c] when its orientation is positive.
    add([a, b, c], side)
  }
  assert.equal(strictVertices.size, P.length, 'an extreme vertex was not certified')
  assert.equal(polygon.size, strict ? 0 : 1)
  for (const faces of polygon.values()) {
    assert.equal(faces.length, 2)
    const [f, g] = faces,
      common = f.filter((v) => g.includes(v))
    assert.equal(common.length, 2)
    const [u, v] = common,
      r = f.find((x) => !g.includes(x)),
      s = g.find((x) => !f.includes(x))
    const n = (w) => cross(sub(P[v], P[u]), sub(P[w], P[u]))
    assert(dot(n(r), n(s)) < 0n, 'triangles do not split their quadrilateral')
  }

  const nf = bd.size
  assert.equal(nf, F.length)
  for (let i = 0; i < C.length; i++) {
    const t = C[i],
      k = key(t),
      v = det(...t)
    assert(v !== 0n, 'flat cell ' + k)
    assert(!seen.has(k), 'duplicate cell ' + k)
    seen.add(k)
    total += v < 0n ? -v : v
    if (i)
      assert.equal(
        t.filter((x) => C[i - 1].includes(x)).length,
        3,
        'broken path ' + i + ' ' + k + ' ' + C[i - 1],
      )
    for (let j = 0; j < 4; j++)
      add(
        t.filter((_, l) => j !== l),
        sign(v) * (j % 2 ? -1 : 1),
      )
  }
  for (const [k, [p, n]] of bd)
    assert(p === 0 && n === 2, 'bad incidence ' + k + ' ' + p + ' ' + n)
  assert.equal(hull, total)
  return { vertices: P.length, facets: F.length, cells: C.length, weak, faces: bd.size }
}
function fronts(A, sel) {
  const { D, a, b, c, d, X, P } = A,
    det = detFor(P)
  const [r, s] = sel.slice(0, 2).map((i) => X[i]),
    o = sign(det(r, s, a, b))
  assert(o)
  const dir = ([u, v]) => o * sign(det(r, s, u, v))
  // Actual signs are needed only on the row chosen at each step, not on all D.
  let tris = D.map(([i, j, k]) => (o * sign(det(r, i, j, k)) > 0 ? [i, j, k] : [i, k, j]))
  const vertical = new Map(),
    used = new Set(),
    events = []
  for (let i = 0; i < tris.length; i++)
    for (const e of edges(tris[i]))
      if (!dir(e)) {
        const k = edgeKey(e),
          list = vertical.get(k) ?? []
        list.push(i)
        vertical.set(k, list)
      }
  function path(E) {
    assert(E.length === 1 || E.length === 2)
    if (E.length === 2 && E[0][1] !== E[1][0]) E.reverse()
    assert(E.length === 1 || E[0][1] === E[1][0])
    return E
  }
  for (let i = 0; i < tris.length; i++)
    if (!used.has(i)) {
      const t = tris[i],
        z = edges(t).find((e) => !dir(e))
      const group = z ? vertical.get(edgeKey(z)) : [i]
      assert.equal(group.length, z ? 2 : 1)
      for (const j of group) {
        assert(!used.has(j))
        used.add(j)
      }
      const T = group.map((j) => tris[j]),
        E = T.flatMap(edges)
      const lo = path(E.filter((e) => dir(e) > 0)),
        hi = path(E.filter((e) => dir(e) < 0).map(([v, u]) => [u, v]))
      assert.equal(lo[0][0], hi[0][0])
      assert.equal(lo.at(-1)[1], hi.at(-1)[1])
      events.push({ T, lo, hi })
    }
  const E = [null],
    L = [
      d === null
        ? [[a, b]]
        : [
            [a, d],
            [d, b],
          ],
    ]
  while (events.length) {
    const l = L.at(-1)
    const j = events.findIndex(({ lo }) => {
      const p = l.findIndex((e) => sameEdge(e, lo[0]))
      return p >= 0 && lo.every((e, i) => l[i + p] && sameEdge(l[i + p], e))
    })
    assert(j >= 0, 'no available next event')
    const t = events.splice(j, 1)[0],
      p = l.findIndex((e) => sameEdge(e, t.lo[0]))
    E.push(t)
    L.push([...l.slice(0, p), ...t.hi, ...l.slice(p + t.lo.length)])
  }
  assert.deepEqual(L.at(-1), [
    [a, c],
    [c, b],
  ])
  const k = E.length - 1
  const inside = D.filter((t) => t.includes(a) && t.includes(b)).length === 2
  const singles = L.slice(1, -1).filter((l) => l.length === 1)
  assert.equal(singles.length, inside ? 1 : 0)
  if (inside) assert.deepEqual(singles[0], [[a, b]])
  return { E, L, k, o }
}

// The one-passage examples and the local extension use no internal ab.
// Their assignment takes one selected label per group.
function sweep(A, sel, withGaps = true) {
  const { X, P } = A,
    det = detFor(P)
  const { E, L, k, o } = fronts(A, sel)
  assert(sel.length >= k)
  const S = [0, ...sel.slice(0, k), X.length - 1],
    Y = S.map((i) => X[i])
  for (let i = 1; i < k; i++) {
    assert(S[i + 1] >= S[i] + (withGaps ? 2 : 1) && L[i].length >= 2)
    for (const [u, v] of L[i])
      assert(o * sign(det(Y[i], Y[i + 1], u, v)) > 0, 'bad row determinant ' + [i, u, v])
  }
  return { E, L, S, Y, k }
}

function construct(A, sel, policy = 0) {
  const { a, b, d, X } = A,
    { E, L, S, Y, k } = sweep(A, sel)
  const enter = [],
    exit = [],
    bridges = [],
    detours = span(k + 1, () => new Map())
  let redirected = 0,
    twobridges = 0
  exit[0] = d === null ? 0 : policy & 1
  let path =
    d === null
      ? span(S[1] - 1, (h) => [a, b, X[h + 1], X[h + 2]])
      : staircase(a, b, X, 0, S[1])
  if (d !== null && exit[0] === 0) path.reverse()
  const broken = (r, pos) => r > 0 && r < k && Math.min(enter[r], exit[r]) === pos
  for (let i = 1; i <= k; i++) {
    const { T, lo, hi } = E[i],
      prev = L[i - 1][exit[i - 1]]
    const owner = (e) => {
      const t = T.find((t) => e.every((v) => t.includes(v)))
      assert(t)
      return [Y[i], ...t]
    }
    const start = lo.findIndex((e) => sameEdge(e, prev))
    let target
    if (start >= 0) {
      target = hi[T.length === 2 ? 1 - start : ((policy >> 1) & 1) * (hi.length - 1)]
      bridges[i] = [owner(prev)]
      if (T.length === 2) {
        bridges[i].push(owner(target))
        twobridges++
      }
    } else {
      target = prev
      bridges[i] = []
      let installed = false
      for (const [row, pair] of [
        [i - 1, lo],
        [i, hi],
      ])
        if (pair.length === 2) {
          const j = L[row].findIndex((e) => sameEdge(e, pair[0]))
          assert(j >= 0 && sameEdge(L[row][j + 1], pair[1]))
          if (detours[row].has(j)) {
            redirected++
            continue
          }
          const det = [owner(pair[0])]
          if (T.length === 2) det.push(owner(pair[1]))
          detours[row].set(j, det)
          installed = true
          break
        }
      assert(installed, 'competing detours')
    }
    enter[i] = L[i].findIndex((e) => sameEdge(e, target))
    assert(enter[i] >= 0)
    if (i < k)
      exit[i] =
        enter[i] +
        (enter[i] === 0 ? 1 : enter[i] === L[i].length - 1 ? -1 : policy & 4 ? -1 : 1)
  }
  for (let i = 1; i < k; i++) {
    path.push(...bridges[i])
    const ring = [
      ...L[i].map((e) => [Y[i], Y[i + 1], ...e]),
      ...staircase(a, b, X, S[i], S[i + 1]).reverse(),
    ]
    const step = enter[i] - exit[i]
    let j = enter[i]
    for (let h = 0; h < ring.length; h++) {
      path.push(ring[j])
      if (h + 1 === ring.length) {
        assert.equal(j, exit[i])
        break
      }
      const p = (j + step + ring.length) % ring.length,
        idx = Math.min(j, p)
      if (Math.abs(j - p) === 1 && detours[i].has(idx)) {
        assert(!broken(i, idx))
        const det = detours[i].get(idx)
        path.push(...(step > 0 ? det : [...det].reverse()))
        detours[i].delete(idx)
      }
      j = p
    }
    assert(!detours[i].size)
  }
  assert.equal(detours[0].size + detours[k].size, 0)
  const last = staircase(a, b, X, S[k], S[k + 1])
  path.push(...bridges[k], ...(enter[k] === 0 ? last : last.reverse()))
  if (d === null) assert([a, b, X[1]].every((v) => path[0].includes(v)))
  return {
    path,
    stats: {
      events: k,
      vertical: E.filter((e) => e?.T.length === 2).length,
      twobridges,
      redirected,
      maxRow: Math.max(...L.map((r) => r.length)),
    },
  }
}
// A gap-free sweep when no edge of D is vertical. Its rows use opposite ends.
function compact(A, sel, policy = 0) {
  const { D, a, b, c, d, z = null } = A,
    { E, L, S, Y, k } = sweep(A, sel, false)
  assert.equal(d, null)
  assert.equal(k, D.length)
  assert(S.every((x, i) => x === i))
  const path = [],
    detours = span(k + 1, () => new Map()),
    bridge = []
  let left = !(policy & 1)
  for (let i = 1; i <= k; i++) {
    const { T, lo, hi } = E[i],
      e = left ? L[i - 1][0] : L[i - 1].at(-1)
    assert.equal(T.length, 1)
    const cell = [Y[i], ...T[0]]
    if (lo.some((f) => sameEdge(e, f)) && (z === null || (i > 1 && i < k))) bridge[i] = cell
    else {
      const [row, q] = lo.length === 2 ? [i - 1, lo] : [i, hi]
      assert(row >= 1 && row < k)
      const j = L[row].findIndex((f) => sameEdge(f, q[0]))
      assert(j >= 0 && !detours[row].has(j))
      detours[row].set(j, cell)
    }
    left = !left
  }
  left = !(policy & 1)
  for (let i = 1; i <= k; i++) {
    if (bridge[i]) path.push(bridge[i])
    if (i === k) break
    const linear = L[i].flatMap((e, j) => {
      const cell = [Y[i], Y[i + 1], ...e]
      return detours[i].has(j) ? [cell, detours[i].get(j)] : [cell]
    })
    path.push(...(left ? linear : linear.reverse()))
    left = !left
  }
  if (z === null) assert([a, b, Y[1]].every((v) => path[0].includes(v)))
  else {
    assert(k % 2 === 1 && !(policy & 1))
    for (let i = k - 1; i > 0; i--) path.push([z, a, Y[i], Y[i + 1]])
    assert.equal(path.at(-1).filter((v) => path[0].includes(v)).length, 3)
  }
  return {
    path,
    stats: {
      events: k,
      vertical: 0,
      maxRow: Math.max(...L.map((r) => r.length)),
      gapFree: true,
    },
  }
}
function project(A, path) {
  const { D, P, a, b, c, X, z = null } = A,
    inner = new Set(X.slice(1, -1)),
    answer = {}
  if (z !== null) inner.add(z)
  for (const tip of [a, b, c]) {
    const img = path
      .map((t) => t.map((v) => (inner.has(v) ? tip : v)))
      .filter((t) => new Set(t).size === 4)
    const pull = D.filter((t) => !t.includes(tip)).map((t) => [tip, ...t])
    assert.deepEqual(img.map(key).sort(), pull.map(key).sort())
    const discontinuities = img.filter(
      (t, i) => i && t.filter((v) => img[i - 1].includes(v)).length !== 3,
    ).length
    answer[tip] = [img.length, discontinuities]
  }
  return answer
}
function local(seed, close = false) {
  const V = big(seed.vertices),
    [a, b, c] = seed.facets[0],
    D = seed.facets.slice(1),
    d = null
  const H = 1n << 170n,
    B = 1n << 400n,
    Q = 44n,
    H2 = H * H,
    K = Q * H2 * B * B
  const w = V.find((_, i) => ![a, b, c].includes(i))
  const M = span(3, (r) => (13n * V[a][r] + 31n * V[b][r]) * H2)
  const p = span(
    3,
    (r) => Q * (H2 * V[a][r] + H * (V[b][r] + V[c][r] - 2n * V[a][r]) + V[a][r] - w[r]),
  )
  const P = V.map((q) => q.map((t) => K * t)),
    X = [null]
  for (let i = 1n; i <= D.length; i++) {
    X.push(P.length)
    P.push(
      span(
        3,
        (r) => (B * B - i * i) * p[r] + i * B * (Q * H2 * V[c][r] - M[r]) + i * i * M[r],
      ),
    )
  }
  X.push(c)
  let z = null
  if (close) {
    z = P.length
    const W = span(
      3,
      (r) => B * B * p[r] + BigInt(D.length - 1) * B * (Q * H2 * V[c][r] - M[r]),
    )
    P.push(span(3, (r) => (P[a][r] + W[r]) / 2n))
  }
  // Any original ordered triple not containing a has nonzero determinant at a.
  // Integer coordinates make its magnitude at least one. Moving a by less
  // than 2^-120 changes it by less than 6 (2^35)^2 2^-120, hence not its sign.
  const det = detFor(V),
    abs = (x) => (x < 0n ? -x : x)
  assert(V.flat().every((x) => abs(x) < 1n << 34n))
  assert(
    P.slice(V.length).every((q) => q.every((x, i) => abs(x - P[a][i]) * (1n << 120n) < K)),
  )
  for (let i = 0; i < V.length; i++)
    for (let j = 0; j < i; j++)
      for (let k = 0; k < j; k++) if (![i, j, k].includes(a)) assert(det(a, i, j, k) !== 0n)
  // The divided difference of the determinant on uw is bilinear in
  // the two parameters. Signs at the corners certify the entire square.
  const e = span(3, (r) => Q * H2 * V[c][r] - M[r]),
    f = sub(M, p)
  const scaled = V.map((v) => v.map((t) => Q * H2 * t))
  const triple = (x, y, z) => dot(cross(x, y), z)
  for (const [u, w] of D.flatMap(edges)) {
    const i = sub(scaled[u], p),
      j = sub(scaled[w], p),
      t = BigInt(D.length)
    const l = triple(e, i, j) * B * B,
      m = triple(f, i, j) * B,
      n = triple(e, f, sub(j, i))
    assert(l !== 0n)
    for (const s of [0n, t])
      for (const r of [0n, t])
        assert.equal(sign(l + (s + r) * m + s * r * n), sign(l), 'arc sign changed')
  }
  if (close) {
    const test = detFor(P)
    const visible = new Set(span(D.length - 1, (h) => key([a, X[h + 1], X[h + 2]])))
    for (const face of boundary({ D, a, b, d, X })) {
      const witness = [a, b, c, V.length].find((v) => !face.includes(v))
      const inside = sign(test(...face, witness))
      assert(inside)
      assert.equal(
        sign(test(...face, z)),
        visible.has(key(face)) ? -inside : inside,
        'visibility',
      )
    }
  }

  return { D, P, a, b, c, d, X, z }
}
// A true edge ab is crossed by replacing the part of the sweep where
// the front has one edge. A passage is a list of tetrahedra. Its first
// and last contacts are recovered directly from their vertex labels.
function replacement(A, E, L, o, i, s, t) {
  const { X, P, d } = A,
    det = detFor(P)
  let { a, b } = A
  assert.deepEqual(L[i], [[a, b]])
  const p = L[i - 1][0][1],
    q = L[i + 1][0][1]
  assert.deepEqual(L[i - 1], [
    [a, p],
    [p, b],
  ])
  assert.deepEqual(L[i + 1], [
    [a, q],
    [q, b],
  ])
  assert(o * sign(det(a, b, p, q)) > 0, 'the six-cell construction needs a true edge')
  if (det(X[s], X[t], p, q) !== 0n) {
    let h = s
    while (h < t && det(X[h], X[h + 1], p, q) === 0n) h++
    assert(h < t)
    const y = X[h],
      z = X[h + 1]
    if (o * sign(det(y, z, q, p)) < 0) [a, b] = [b, a]
    const paths = [
      [
        [a, p, y, q],
        [a, b, p, q],
        [b, p, z, q],
      ],
      [
        [y, z, p, b],
        [y, z, q, p],
        [y, z, a, q],
      ],
    ]
    return { from: i, to: i + 1, start: h, end: h + 1, lo: 0, hi: 0, paths, kind: 'six' }
  }

  // Trace the vertical pairs immediately below apb backwards.
  const x = X[s],
    v = [p]
  let from = i
  while (from > 1 && E[from - 1].T.length === 2) {
    from--
    const r = L[from - 1][0][1]
    assert.deepEqual(L[from - 1], [
      [a, r],
      [r, b],
    ])
    assert.equal(det(x, X[t], r, q), 0n)
    v.push(r)
  }
  const r = v.at(-1),
    h = v.length - 1,
    source = from === 1
  let lo = 0,
    w
  if (source) {
    assert.equal(r, d)
    v.push(...X.slice(1, s + 1))
  } else {
    // Read the last contraction as awrb -> arb, reflecting if needed.
    from--
    const lower = L[from - 1]
    assert.equal(lower.length, 3)
    if (lower[0][1] === r) {
      lo = 1
      ;[a, b] = [b, a]
    }
    w = lower[lo][1]
    assert(E[from].T[0].every((u) => [a, w, r].includes(u)))
    assert.equal(sign(det(x, X[t], w, r)), sign(det(x, X[t], a, r)))
    v.push(x)
  }
  const fan = (u) => span(v.length - 1, (j) => [u, v[j], v[j + 1], q])
  const order = [...fan(a).reverse(), [a, b, p, q], ...fan(b)]
  const paths = source
    ? [order]
    : [[[a, w, x, q]], [[w, r, x, q], [a, w, r, q], ...order.slice(1)]]
  return {
    from,
    to: i + 1,
    start: s,
    end: s,
    lo,
    hi: 0,
    paths,
    source,
    h,
    kind: source ? 'fan' : lo ? 'right flip' : 'left flip',
  }
}

function chooseLinks(t, i, L, policy) {
  if (t.paths) return t
  const j = L[i - 1].findIndex((e) => sameEdge(e, t.lo[0]))
  if (t.T.length === 2) return { lo: j, hi: j }
  const expand = t.lo.length === 1,
    small = expand ? L[i - 1] : L[i]
  const left = j > 0 && (j === small.length - 1 || !(policy & 1))
  const p = left ? j - 1 : j,
    q = left ? j - 1 : j + 1
  return expand ? { lo: p, hi: q } : { lo: q, hi: p }
}

// Two passages through a row. At a front with at least three edges the
// two cuts in a row cycle are distinct. Otherwise use consecutive rows.
function cycle(A, sel, policy = 0) {
  const { a, b, d, X, P } = A,
    N = X.length - 2,
    det = detFor(P)
  let { E, L, k, o } = fronts(A, sel)
  const groups = k,
    vertical = E.filter((t) => t?.T.length === 2).length
  let bridge = null,
    center
  if (d !== null && L.some((l) => l.length === 1)) {
    // Choose the drawing pair at slots 2t_- - 1 and 2t_- (one-based).
    const i = L.findIndex((l) => l.length === 1)
    const lower = E.slice(1, i + 1).reduce((n, e) => n + e.T.length, 0)
    center = 2 * lower - 2
    const [s, t] = sel.slice(center, center + 2)
    const drawing = fronts(A, [s, t])
    E = drawing.E
    L = drawing.L
    k = drawing.k
    o = drawing.o
    const j = L.findIndex((l) => l.length === 1)
    assert.equal(
      E.slice(1, j + 1).reduce((n, e) => n + e.T.length, 0),
      lower,
    )
    bridge = replacement(A, E, L, o, j, s, t)
    const { from, to } = bridge
    E.splice(from, to - from + 1, bridge)
    L.splice(from, to - from)
    k = E.length - 1
  }
  const events = E.map((t, i) =>
    !i || (d === null && i === 1) ? null : chooseLinks(t, i, L, policy),
  )
  const cost = (i) => (L[i].length > 2 && events[i].hi === events[i + 1].lo ? 2 : 1)
  let repeats = 0,
    thin = 0,
    gapped = 0
  const start = [null],
    end = [null]
  if (bridge) {
    const m = bridge.from
    start[m] = bridge.start
    end[m] = bridge.end
    let cursor = center
    for (let i = m - 1; i >= 1; i--) {
      cursor -= cost(i)
      start[i] = end[i] = sel[cursor]
    }
    cursor = center + 2
    for (let i = m + 1; i <= k; i++) {
      start[i] = end[i] = sel[cursor]
      if (i < k) cursor += cost(i)
    }
  } else {
    let cursor = 0
    for (let i = 1; i <= k; i++) {
      start[i] = end[i] = i === 1 && d === null ? 1 : sel[cursor++]
      if (i < k && cost(i) === 2) cursor++
    }
  }
  for (let i = 1; i <= k; i++) {
    assert(1 <= start[i] && start[i] <= end[i] && end[i] < N)
    if (i < k) assert(end[i] < start[i + 1])
  }
  const C = [],
    adj = []
  function add(t) {
    C.push(t)
    adj.push([])
    return C.length - 1
  }
  function link(i, j) {
    assert(i !== j && Number.isInteger(i) && Number.isInteger(j))
    adj[i].push(j)
    adj[j].push(i)
  }
  function two(p, q) {
    link(p[0], q[0])
    link(p[1], q[1])
  }
  function row(l, s, t) {
    return l.map(([u, v]) => {
      assert(o * sign(det(X[s], X[t], u, v)) > 0, 'row is not positive')
      return add([X[s], X[t], u, v])
    })
  }
  function bare(l, s, t) {
    assert(l.length === 2 && s < t)
    let first, last
    for (let h = s; h < t; h++) {
      const r = row(l, h, h + 1)
      if (last) two(last, r)
      else first = r
      last = r
      thin++
    }
    return { first, last }
  }
  function closed(l, s, t, p, q) {
    assert(s + 1 < t && p !== q && p >= 0 && q >= 0 && p + 1 < l.length && q + 1 < l.length)
    const r = row(l, s, t)
    const ring = [...r, ...staircase(a, b, X, s, t).reverse().map(add)]
    for (let j = 0; j < ring.length; j++)
      if (j !== p && j !== q) link(ring[j], ring[(j + 1) % ring.length])
    gapped++
    return { first: r.slice(p, p + 2), last: r.slice(q, q + 2) }
  }
  const gaps = []
  if (d !== null && !bridge?.source) {
    gaps[0] = bare(L[0], 1, start[1])
    link(...gaps[0].first)
  }
  for (let i = 1; i < k; i++) {
    const l = L[i],
      s = end[i],
      t = start[i + 1]
    if (l.length === 2) {
      gaps[i] = bare(l, s, t)
      continue
    }
    const p = events[i].hi,
      q = events[i + 1].lo
    if (p !== q) gaps[i] = closed(l, s, t, p, q)
    else {
      const mid = sel[sel.indexOf(s) + 1],
        u = (p + 1) % (l.length - 1)
      const r = closed(l, s, mid, p, u),
        w = closed(l, mid, t, u, q)
      two(r.last, w.first)
      gaps[i] = { first: r.first, last: w.last }
      repeats++
    }
  }
  gaps[k] = bare(L[k], end[k], N)
  link(...gaps[k].last)
  for (let i = 1; i <= k; i++) {
    const { T, paths } = E[i],
      r = gaps[i].first,
      x = X[start[i]]
    if (paths) {
      const { source, lo, hi } = E[i]
      function contact(node, l, j, tip, owners) {
        const matches = l
          .slice(j, j + 2)
          .map((e) => [tip, ...e])
          .map((f) => f.every((v) => C[node].includes(v)))
        assert.equal(matches.filter(Boolean).length, 1)
        link(node, owners[matches.indexOf(true)])
      }
      for (const passage of paths) {
        const v = passage.map(add)
        for (let j = 1; j < v.length; j++) link(v[j - 1], v[j])
        if (source) contact(v[0], L[i], hi, x, r)
        else contact(v[0], L[i - 1], lo, x, gaps[i - 1].last)
        contact(v.at(-1), L[i], hi, X[end[i]], r)
      }
      continue
    }
    if (!events[i]) {
      const node = add([x, ...T[0]])
      link(node, r[0])
      link(node, r[1])
      continue
    }
    const u = gaps[i - 1].last
    for (let j = 0; j < 2; j++) {
      const f = L[i - 1][events[i].lo + j],
        g = L[i][events[i].hi + j]
      if (sameEdge(f, g)) link(u[j], r[j])
      else {
        const tri = T.find((t) => [...f, ...g].every((v) => t.includes(v)))
        assert(tri)
        const node = add([x, ...tri])
        link(u[j], node)
        link(node, r[j])
      }
    }
  }
  const path = []
  let current = 0,
    prev = -1
  do {
    assert(adj[current].length === 2 && path.length < C.length)
    path.push(C[current])
    const next = adj[current].find((j) => j !== prev)
    prev = current
    current = next
  } while (current !== 0)
  assert.equal(path.length, C.length)
  assert.equal(path.at(-1).filter((v) => path[0].includes(v)).length, 3)
  const stats = {
    cycle: true,
    events: groups,
    vertical,
    thin,
    gapped,
    repeats,
    maxRow: Math.max(...L.map((r) => r.length)),
  }
  if (bridge) {
    stats.replacement = bridge.kind
    stats.absorbedPairs = bridge.h ?? 0
  }
  return { path, stats }
}

// Arc in Example 3.3, scaled to integers. Extra arc vertices before d
// and after c put nontrivial disks on the two sides of the section.
// A displacement in the first coordinate changes only selected tests.
function arc(name) {
  const a = 0,
    b = 1,
    diagonal = name.startsWith('diagonal')
  const tall = name.includes('chain'),
    tilt = name.includes('skew')
  const left = tall ? 3 : 0,
    right = tall ? 1 : 0
  const N = tall
    ? 4 * (2 + 2 * (left + right)) + 1
    : name === 'tiny'
      ? 1
      : name === 'minimum'
        ? 7
        : 9
  const U = N + 1 + left + right,
    S = 10000n,
    V = BigInt(U),
    K = V * V * S
  const P = [
    [-K, 0n, 0n],
    [K, 0n, 0n],
  ]
  for (let j = 0; j <= U; j++) {
    const i = BigInt(j)
    const shift =
      (j === left && name.includes('flip')) ||
      (j === 0 && tilt) ||
      (j === 4 && name === 'delayed')
    const dx = shift ? (name.includes('left') ? -1n : 1n) : 0n
    if (diagonal) P.push([0n, V * (V - 2n * i) * S, 4n * i * (V - i) * S])
    else P.push([dx, V * (V - i) * S, i * (2n * V - i) * S])
  }
  const d = 2 + left,
    c = d + N + 1
  const D = [
    [a, b, 2],
    [a, b, U + 2],
  ]
  for (let i = 2; i < U + 2; i++) if (i < d || i >= c) D.push([a, i, i + 1], [b, i, i + 1])
  if (name === 'chain-polygon') {
    // A point just across the diagonal ap of the facet abpw. Replace
    // triangle ap p_1 by three triangles on the old vertices and w.
    const w = P.length,
      p = 2
    P.push([-K / 2n - 1n, K / 2n, 0n])
    const old = D.findIndex((t) => key(t) === key([a, p, p + 1]))
    assert(old >= 0)
    D.splice(old, 1, [a, p, w], [a, p + 1, w], [w, p, p + 1])
  }
  const X = span(N + 2, (i) => d + i)
  return { a, b, c, d, X, D, P }
}

// Cut at abx_j. A side with a single disk triangle uses the chain
// about ab. On a larger side open the cycle at the section owner.
function split(A, policy = 0) {
  const { a, b, d, c, P, X } = A,
    N = X.length - 2,
    j = Math.ceil(N / 2)
  const { E, L } = fronts(A, [2, 4])
  const i = L.findIndex((l) => l.length === 1)
  assert(i > 0)
  if (A.D.length === 2) {
    assert.deepEqual(L, [
      [
        [a, d],
        [d, b],
      ],
      [[a, b]],
      [
        [a, c],
        [c, b],
      ],
    ])
    assert.equal(N, 9)
  }
  const section = [a, b, X[j]]
  function piece(groups, indices) {
    const D = groups.flatMap((e) => e.T),
      Y = [null, ...indices],
      n = Y.length - 2
    const side = { D, P, a, b, c: Y.at(-1), d: null, X: Y }
    let path
    if (D.length === 1) {
      path = span(n, (h) => [a, b, Y[h + 1], Y[h + 2]])
    } else {
      const sel = span(Math.floor((n - 1) / 2), (i) => 2 * i + 2)
      path = cycle(side, sel, policy).path
      const at = path.findIndex((t) => section.every((v) => t.includes(v)))
      assert(at >= 0)
      path = path.slice(at).concat(path.slice(0, at))
    }
    assert(section.every((v) => path[0].includes(v)))
    const F = boundary(side),
      V = [...new Set(F.flat())]
    const local = (t) => t.map((v) => V.indexOf(v))
    certify(
      V.map((v) => P[v]),
      F.map(local),
      path.map(local),
    )
    return path
  }
  const lower = piece(E.slice(1, i + 1), X.slice(0, j + 1).reverse())
  const upper = piece(E.slice(i + 1), X.slice(j))
  const path = lower.reverse().concat(upper)
  if (A.D.length === 2) {
    assert.equal(path.length, 10)
    assert.deepEqual(
      path.map(key),
      span(N + 1, (h) => key([a, b, X[h], X[h + 1]])),
    )
    if (detFor(P)(a, b, c, d) === 0n) {
      // Every possible owner of abd contains a separating full section.
      const det = detFor(P)
      for (const v of X.slice(1, -1)) {
        assert.equal(sign(det(a, b, v, d)) * sign(det(a, b, v, c)), -1)
        for (const t of path) {
          const sides = new Set(t.map((r) => sign(det(a, b, v, r))).filter((x) => x))
          assert.equal(sides.size, 1)
        }
      }
    }
  }
  return {
    path,
    stats: { middleFront: L[i], section, sideCells: [lower.length, upper.length] },
  }
}

function singleTriangle() {
  const { a, b, c, X, P } = arc('tiny')
  const A = { a, b, c, d: null, D: [[a, b, c]], X: [null, ...X], P }
  const path = [[a, b, X[0], c], ...staircase(a, b, A.X, 1, A.X.length - 1)]
  return { A, path, stats: { cycle: true } }
}

function simple(name, wide = false) {
  const a = 0,
    b = 1,
    c = 2
  let pts = [
      [-4, 0, 0],
      [4, 0, 0],
      [0, 5, 0],
      [0, 1, -3],
    ],
    d = null
  let D = [
    [0, 1, 3],
    [0, 3, 2],
    [1, 3, 2],
  ]
  if (name === 'skew' || name === 'skew-flat') {
    d = 3
    pts = [
      [-4, 1, -1],
      [4, 2, -1],
      [0, 5, 0],
      [0, 0, 0],
      [0, 1, -4],
      [0, 3, -6],
    ]
    if (name === 'skew') pts[4][0] = 1
    D = [
      [a, d, 4],
      [b, d, 4],
      [a, 4, 5],
      [b, 4, 5],
      [a, 5, c],
      [b, 5, c],
    ]
  }
  if (name === 'mixed') {
    // Two successive expansions and a vertical pair on a smaller part of one frontier.
    pts = [
      [-40, 0, 0],
      [40, 0, 0],
      [0, 50, 0],
      [20, 10, -20],
      [0, 22, -16],
      [20, 22, -8],
    ]
    D = [
      [a, b, 3],
      [b, 3, 5],
      [a, 3, 4],
      [a, c, 4],
      [3, c, 4],
      [3, 5, c],
      [b, 5, c],
    ]
  }
  if (name === 'polygon') {
    // Rectangular base pyramid, one quadrilateral on the complementary disk.
    pts = [
      [-4, 0, 0],
      [4, 0, 0],
      [0, 5, 0],
      [-4, 1, -3],
      [4, 1, -3],
    ]
    D = [
      [a, b, 3],
      [b, 3, 4],
      [a, c, 3],
      [3, c, 4],
      [b, c, 4],
    ]
  }
  const N = D.length * (wide ? 4 : 2) + 1,
    U = BigInt(N + 1),
    P = big(pts).map((p) => p.map((v) => v * U * U))
  const X = [d]
  for (let i = 1n; i < U; i++) {
    X.push(P.length)
    P.push([0n, BigInt(pts[c][1]) * i * U, i * (U - i)])
  }
  X.push(c)
  return { D, P, a, b, c, d, X }
}
function hard(seed, quad, wide = false) {
  const V = big(seed.vertices),
    [a, b, c] = seed.facets[0]
  const other = seed.facets.findIndex((f, i) => i && f.includes(a) && f.includes(b))
  const d = quad ? seed.facets[other].find((v) => v !== a && v !== b) : null
  const D = seed.facets.filter((_, i) => i && (!quad || i !== other))
  const N = D.length * (wide ? 4 : 2) + 1,
    U = BigInt(N + 1),
    G = 1n << 200n,
    Q = 44n,
    H = quad ? 1n << 160n : 1n
  const M = span(3, (i) => 13n * V[a][i] + 31n * V[b][i])
  const P = V.map((p) => p.map((v) => 2n * Q * G * H * U * U * v)),
    X = [d]
  const w = V.find((_, i) => ![a, b, c].includes(i))
  for (let i = 1n; i < U; i++) {
    const j = U - i
    X.push(P.length)
    P.push(
      span(3, (h) => {
        const r = M[h] - Q * V[c][h]
        if (quad)
          return (
            2n * G * H * U * U * M[h] +
            (2n * j * U * H + i * j) * r +
            (2n * i * U * H + i * j) * (M[h] - Q * V[d][h])
          )
        return 2n * G * U * (j * M[h] + i * Q * V[c][h]) + 2n * i * j * (M[h] - Q * w[h])
      }),
    )
  }
  X.push(c)
  return { D, P, a, b, c, d, X }
}
const encode = (x) =>
  JSON.stringify(x, (_, v) => (typeof v === 'bigint' ? v.toString() + 'n' : v)).replace(
    /"(-?\d+)n"/g,
    '$1',
  )
const pairwise = argv.includes('--pairwise')
const checker = fileURLToPath(new URL('./intersections.py', import.meta.url))
let emitted = false
function run(name, A, method, expect = null) {
  if (emit && emit !== name) return
  const F = boundary(A),
    tight = name.startsWith('hard-local')
  const sel = span(method === cycle ? 2 * A.D.length - 1 : A.D.length, (i) =>
    tight ? i + 1 : 2 * i + 2,
  )
  const counts = [],
    meshes = new Map()
  const strict = !name.includes('polygon') && !name.startsWith('diagonal')
  const trials = A.P.length >= 100 ? 1 : method === construct ? 8 : method === cycle ? 2 : 1
  for (let h = 0; h < trials; h++) {
    const { path, stats } = method === split ? split(A, h) : method(A, sel, h)
    if (tight || name === 'hard-triangle') stats.collapses = project(A, path)
    if (A.z != null) stats.cycle = true
    if (expect) assert.equal(stats.replacement, expect)
    const C = certify(A.P, F, path, strict)
    if (stats.cycle) assert.equal(path.at(-1).filter((v) => path[0].includes(v)).length, 3)
    if (emit) {
      emitted = true
      console.log(
        encode({ vertices: A.P, facets: F, cells_in_path_order: path, cycle: !!stats.cycle }),
      )
      return
    }
    if (pairwise && A.P.length < 100) meshes.set(path.map(key).sort().join('|'), path)
    counts.push({ ...C, ...stats })
  }
  const summary = {
    ...counts[0],
    policies: counts.length,
    maxRedirect: Math.max(...counts.map((s) => s.redirected ?? 0)),
  }
  if (meshes.size) {
    const input = encode({ vertices: A.P, meshes: [...meshes.values()] })
    const pairs = JSON.parse(
      execFileSync('python3', ['-B', checker], { input, encoding: 'utf8' }),
    )
    assert.deepEqual(
      pairs,
      [...meshes.values()].map((c) => (c.length * (c.length - 1)) / 2),
    )
    if (name === 'polygon-cycle') assert.deepEqual(pairs, [1275, 1225])
    summary.pairs = pairs
  }
  console.log(name, JSON.stringify(summary))
}
for (const name of ['tetra-flat', 'skew-flat', 'skew', 'polygon', 'mixed']) {
  run(name, simple(name), construct)
  run(name + '-cycle', simple(name, true), cycle)
}
for (const name of ['one-edge', 'chain', 'diagonal', 'diagonal-chain'])
  run(name, arc(name), split)
const other = arc('diagonal')
other.D = [
  [other.a, other.d, other.c],
  [other.b, other.d, other.c],
]
run('diagonal-other-cycle', other, cycle)
for (const [name, kind] of [
  ['minimum', 'fan'],
  ['one-edge', 'fan'],
  ['chain', 'fan'],
  ['skew-left', 'six'],
  ['skew-right', 'six'],
  ['chain-flip-left', 'left flip'],
  ['chain-flip-right', 'right flip'],
  ['chain-skew-left', 'six'],
  ['delayed', 'six'],
  ['chain-polygon', 'left flip'],
])
  run(name + '-cycle', arc(name), cycle, kind)
const tiny = singleTriangle()
run('single-triangle-cycle', tiny.A, () => tiny)

if (argv.includes('--hard') || emit.startsWith('hard')) {
  const seed = JSON.parse(readFileSync(new URL('./seed84.json', import.meta.url), 'utf8'))
  run('hard-triangle', hard(seed, false), construct)
  run('hard-quadrangle', hard(seed, true), construct)
  run('hard-triangle-cycle', hard(seed, false, true), cycle)
  run('hard-quadrangle-cycle', hard(seed, true, true), cycle)
  if (!emit || emit === 'hard-local') run('hard-local', local(seed), compact)
  if (!emit || emit === 'hard-local-cycle') run('hard-local-cycle', local(seed, true), compact)
}
if (emit && !emitted) throw Error('unknown example ' + emit)
