// The first pass is exact for arbitrary recursion in all five pieces.
// The second pass bounds the larger class in Corollary five-chain from
// above by giving an arbitrary gap a possibly unattainable capacity.
// Neither pass uses the family's projected vacancies or induction proof.
function gapBound(b,w,h) {
  if (Math.min(w,h) < b) {
    // At most one orientation fits.
    return Math.floor(w/b) * Math.floor(h/3) + Math.floor(w/3) * Math.floor(h/b)
  }
  let waste = 0
  for (const m of [3,b]) {
    // Color by the sum of the cell coordinates modulo m. Each tile uses
    // all colors equally. In the residual x by y corner, color m-1
    // occurs max(0,x+y-m) times. Subtract m times this from x*y.
    const x = w % m, y = h % m
    waste = Math.max(waste, Math.min(x*y, (m-x)*(m-y)))
  }
  return Math.floor((w*h - waste) / (3*b))
}

function solve(b, Jmax, allowFreeGaps) {
  const W = 3 * Jmax * b + 1, H = 4 * b - 2
  const f = Array.from({length: W + 1}, () => new Int32Array(H + 1))
  let cuts = 0, changes = 0
  for (let w = 1; w <= W; w++) {
    for (let h = 1; h <= H; h++) {
      const cap = Math.floor(w * h / (3 * b))
      let best = Math.max(Math.floor(w / b) * Math.floor(h / 3),
                          Math.floor(w / 3) * Math.floor(h / b))
      for (let x = 1; x < w && best < cap; x++)
        best = Math.max(best, f[x][h] + f[w - x][h])
      for (let y = 1; y < h && best < cap; y++)
        best = Math.max(best, f[w][y] + f[w][h - y])
      // Reflect to make x < u, then use a half turn to make x+u <= w.
      for (let x = 1; x < w - 1 && best < cap; x++) {
        for (let u = x + 1; u + x <= w && best < cap; u++) {
          for (let t = 1; t < h - 1 && best < cap; t++) {
            const right = f[w - x][t] + f[w - u][h - t]
            // The other three pieces together have area x*t + u*(h-t).
            if ((best + 1 - right) * 3*b > x*t + u*(h-t)) continue
            for (let c = t + 1; c < h; c++) {
              ++cuts
              best = Math.max(best, right + f[x][c] + f[u][h - c] + f[u - x][c - t])
              if (best === cap) break
            }
          }
        }
      }
      if (allowFreeGaps && best < cap) {
        for (const A of [3,b]) {
          const B = 3*b/A
          for (let x = 0; x <= w; x += B) {
            if ((w-x) % A) continue
            for (let c = 0; c <= h; c += A) {
              if ((h-c) % B) continue
              for (let u = 0; u <= w; u += A) {
                for (let t = 0; t <= h; t += B) {
                  // Both pinwheel orientations and all proper gaps on
                  // the boundary are included. Empty gaps add no cases.
                  const area = (u-x)*(c-t)
                  if (area <= 0 || area === w*h) continue
                  const corners = (x*c + u*(h-c) + (w-x)*t) / (3*b)
                  const gap = gapBound(b, Math.abs(u-x), Math.abs(c-t))
                  const bound = corners + f[w-u][h-t] + gap
                  if (bound > best) changes++
                  best = Math.max(best,bound)
                }
              }
            }
          }
        }
      }
      if (!Number.isInteger(best) || best > cap) throw Error('area bound')
      f[w][h] = best
      if (w > h && w <= H && best !== f[h][w]) throw Error('symmetry')
    }
  }
  const tests = []
  for (let J = 1; J <= Jmax; J++) {
    for (let r = 2; r <= b - 2; r += 3) {
      const w = 3 * J * b + 1, h = 3 * b + r, count = f[w][h]
      if (count !== J * h) throw Error(JSON.stringify({b,J,r,w,h,count}))
      tests.push({w,h,count})
    }
  }
  console.log(JSON.stringify({b,allowFreeGaps,cuts,changes,tests}))
}
for (const [b,Jmax] of [[7,4],[10,3],[13,2],[16,2]]) {
  solve(b,Jmax,false)
  solve(b,Jmax,true)
}
