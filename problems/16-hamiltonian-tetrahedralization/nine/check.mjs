// Finite proof for "Three paths through an even nonagon".
// Run node check.mjs or node check.mjs --trace 0478321.
// A state is an array of pairs of side labels. Sets of states are represented
// by BigInt bit masks. Only the storage and the subset operations use bits.
function check(truth, message) {
  if (!truth) throw Error(message);
}
const range = n => Array.from({length: n}, (_, i) => i);
const ring = range(9);
const mod = i => (i % 9 + 9) % 9;
function choose(A, k) {
  if (!k) return [[]];
  return A.flatMap((x, i) => choose(A.slice(i+1), k-1).map(B => [x, ...B]));
}
function noncrossing(A) {
  if (!A.length) return [[]];
  const out = [];
  for (let j = 1; j < A.length; j += 2)
    for (const P of noncrossing(A.slice(1, j)))
      for (const Q of noncrossing(A.slice(j+1)))
        out.push([[A[0], A[j]], ...P, ...Q]);
  return out;
}
const key = Q => Q.map(([a,b]) => a < b ? ''+a+b : ''+b+a).sort().join('');
const states = choose(ring, 6).flatMap(noncrossing);
const index = new Map(states.map((Q,i) => [key(Q), 1n << BigInt(i)]));
function bit(Q) {
  const b = index.get(key(Q));
  check(b, 'Not a six-contact noncrossing state: '+key(Q));
  return b;
}
const mask = list => list.reduce((a,Q) => a | bit(Q), 0n);
const subset = (U,S) => (U & S) === U;
function mate(Q,x) {
  for (const [a,b] of Q) {
    if (a === x) return b;
    if (b === x) return a;
  }
  return undefined;
}
const active = (Q,x) => mate(Q,x) !== undefined;
const without = (Q,x) => Q.filter(P => !P.includes(x));
const runs = states.filter(Q => Q.every(([a,b]) => b-a === 1 || b-a === 8));
const goals = runs.filter(Q =>
  ring.every(i => [i, mod(i+1), mod(i+2)].some(j => active(Q,j))));
const target = mask(goals);
check(index.size === 420 && runs.length === 30 && goals.length === 21, 'state counts');
console.log('States', states.length, 'consecutive pairings', runs.length, 'targets', goals.length);

// Section 2. The two affected positions are a,b. When both are used,
// connecting their paths is legal only if they have different outside mates.
function extend(Q, i) {
  const a = mod(i-1), b = i, x = mate(Q,a), y = mate(Q,b);
  if (x === undefined && y === undefined) return [];
  if (x === undefined || y === undefined)
    return [Q, Q.map(P => P.map(j => j === a ? b : j === b ? a : j))];
  if (x === b) return [Q];
  return [Q, [...without(without(Q,a),b), [x,y], [a,b]]];
}
const rules = ring.map(i => states.map(Q => [bit(Q), mask(extend(Q,i))]));
function preimage(i,S) {
  let result = 0n;
  for (const [input,outputs] of rules[i]) if (outputs & S) result |= input;
  return result;
}

// Section 6. Explore only new minimal sets. Regardless of this search
// strategy, verify the two inclusions directly on the completed family.
function closure() {
  const family = new Set([target]);
  let frontier = [target];
  const counts = [];
  while (frontier.length) {
    const next = [];
    for (const S of frontier) {
      if (!family.has(S)) continue;
      for (const i of ring) {
        const T = preimage(i,S);
        if (family.has(T)) continue;
        const larger = [];
        let dominated = false;
        for (const U of family) {
          if (subset(U,T)) { dominated = true; break; }
          if (subset(T,U)) larger.push(U);
        }
        if (dominated) continue;
        for (const U of larger) family.delete(U);
        family.add(T);
        next.push(T);
      }
    }
    frontier = next;
    counts.push(family.size);
  }
  const members = [...family];
  const containsMember = S => members.some(U => subset(U,S));
  check(containsMember(target), 'initial inclusion');
  for (const S of members) for (const i of ring)
    check(containsMember(preimage(i,S)), 'preimage inclusion at '+i);
  console.log('Minimal sets by round', counts.join(', '));
  console.log('Preimage inclusions checked', 9*members.length);
  check(counts.join() === '10,55,202,553,1165,1828,2008,2008', 'round counts');
  return members;
}
const family = closure();

// A request is a list of responses. Each response is the set of final
// options for that outcome. Empty responses must never count as successes.
const works = (request,S) =>
  request.length > 0 && request.every(response => (response & S) !== 0n);
const totals = new Map();
function certify(name, requests, description) {
  for (const [j,S] of family.entries()) {
    check(requests.some(request => works(request,S)),
          name+' '+description+' failed on family member '+j);
  }
  totals.set(name, 1 + (totals.get(name) || 0));
}

// Sections 2 and 3. All possible choices of chord tips in an even hexagon.
const tips = range(64).map(w => range(6).filter(i => (w >> i) & 1))
  .filter(E => E.every(i => !E.includes((i+1)%6)));
function hexagon(E) {
  const answers = [];
  for (const A of choose(range(6),4)) {
    if (!E.length) {
      const [x,y] = range(6).filter(i => !A.includes(i));
      if (y-x === 1 || y-x === 5) continue;
    }
    if (E.some(i => !A.includes(i) && !A.includes((i+5)%6))) continue;
    const double = E.filter(i => A.includes(i) && A.includes((i+5)%6));
    if (double.length > 1) continue;
    for (const Q of noncrossing(A)) {
      if (double.length) {
        const i = double[0];
        if (mate(Q,i) !== (i+5)%6) continue;
        if (E.length === 1) {
          const p = without(Q,i)[0].map(v => (v+5-i)%6).sort().join('');
          if (!['02','12','13'].includes(p)) continue;
        }
      }
      answers.push(Q);
    }
  }
  return answers;
}
const shifted = Q => Q.map(P => P.map(i => i+4));
const join = (A,B,p) => [...without(A,p), ...shifted(without(B,5)),
                         [mate(A,p), 4+mate(B,5)]];
function cuts() {
  const withTip5 = tips.filter(E => E.includes(5));
  const onOldSides = tips.filter(E => E.every(i => i > 0 && i < 5));
  check(tips.length === 18 && withTip5.length === 5 && onOldSides.length === 8,
        'hexagon tip sets');
  // A chord gives a deterministic list of possible gluings.
  for (const EA of withTip5) for (const EB of tips) {
    const answers = [];
    for (const A of hexagon(EA)) for (const B of hexagon(EB)) {
      const used = [4,5].filter(p => active(A,p));
      if (active(B,5)) {
        if (used.length === 1) answers.push(join(A,B,used[0]));
      } else if (mate(A,4) === 5) answers.push([...without(A,4), ...shifted(B)]);
    }
    certify('Chord', [[mask(answers)]], EA+' / '+EB);
  }

  for (const EB of onOldSides) {
    const Bset = hexagon(EB);
    // Request a state of B first. Test both locations at which the
    // path from side 5 can leave the triangle that we will delete.
    for (const EA of tips) {
      const Aset = hexagon(EA), requests = [];
      for (const B of Bset) if (active(B,5)) {
        const responses = [];
        for (const p of [4,5]) {
          const compatible = Aset.filter(A => active(A,p) && !active(A,9-p));
          responses.push(mask(compatible.map(A => join(A,B,p))));
        }
        requests.push(responses);
      }
      certify('Interior two-edge cut', requests, EA+' / '+EB);
    }

    // Meeting chords. The four-ear case can be rotated to avoid {1,4}.
    if (EB.join('') === '14') continue;
    const requests = [];
    for (const B of Bset) {
      const responses = [];
      if (active(B,5)) {
        for (const r of [0,2]) {
          // Continue to either side of this ear. Pair the other ear.
          responses.push(mask([r,r+1].map(i =>
            [...shifted(without(B,5)), [i,4+mate(B,5)], [2-r,3-r]])));
        }
      } else {
        for (const [x,y] of B) {
          if (B.some(([u,v]) => u < x && v > y)) continue;
          // Each outermost pair might pass through the deleted triangle.
          const rest = shifted(without(B,x));
          responses.push(mask([0,1].flatMap(i =>
            [2,3].map(j => [...rest, [4+x,j], [4+y,i]]))));
        }
      }
      requests.push(responses);
    }
    certify('Meeting chords', requests, EB);
  }
}
cuts();

// Section 4. Test *all* first images R, even those that overlap U.
// For the later application keep supports only when R and U are disjoint.
// An entry [T,j] records four marks in sorted order and their pairing,
// j=0 for positions 01,23 in that order and j=1 for 03,12.
function coherent(groups,root,U) {
  const [A,B] = groups.filter((_,i) => i !== root);
  const phases = [new Set(), new Set()], supports = [];
  for (const a of A) for (const b of B) {
    const R = [a,b], q = A.indexOf(a) + B.indexOf(b);
    const X = R.filter(i => !U.includes(i)), Y = U.filter(i => !R.includes(i));
    function delta(x,y) {
      const L = mod(x-y);
      const j = R.filter(z => 0 < mod(z-y) && mod(z-y) < L).length;
      return L-3-3*j;
    }
    function add(P) { phases[Math.abs(P)%2].add(((2*q-P)%4+4)%4); }
    if (!X.length) add(0);
    if (X.length === 1) add(delta(X[0],Y[0]));
    if (X.length === 2) {
      for (const [y,z] of [Y,[Y[1],Y[0]]]) {
        const inside = u => mod(u-y) < mod(a-y);
        if (inside(b) === inside(z)) add(delta(a,y)+delta(b,z));
      }
      const T = [a,b,...U].sort((u,v) => u-v);
      for (const j of [0,1])
        if (R.includes(T[0]) !== R.includes(T[1+2*j])) supports.push([T.join(''),j]);
    }
  }
  return phases.every(P => P.size <= 1) ? supports : [];
}
function signedPrescriptions() {
  const list = [];
  for (const M of choose(ring,3)) {
    const A = ring.filter(i => !M.includes(i));
    const groups = M.map((i,j) =>
      range(mod(M[(j+1)%3]-i)).map(x => mod(i+1+x)));
    for (const p of [0,1]) {
      const blue = ring.filter(i => A.filter(j => j<i).length%2 === p);
      const Q = range(3).map(i => [A[2*i+p], A[(2*i+1+p)%6]]);
      for (const U of choose(blue,2)) for (const root of range(3)) {
        const supports = coherent(groups,root,U);
        if (supports.length) list.push([M,bit(Q),supports]);
      }
    }
  }
  return list;
}

// Section 5. For a request using the interval bounds, no exception
// is needed. The rotation proposition supplies additional requests below.
function admissible(E,T) {
  if (E.some(i => T.includes(i) || (!T.includes(mod(i-1)) && !T.includes(mod(i+1)))))
    return false;
  for (const i of ring) for (const [r,bound] of [[3,1],[4,2],[5,3],[6,3]]) {
    if (E.includes(i) || E.includes(mod(i+r))) continue;
    const number = T.filter(v => 0 < mod(v-i) && mod(v-i) < r).length;
    if (number > bound) return false;
  }
  return true;
}
const rotation = i => [[[1,2],[4,5],[6,7]], [[0,1],[4,5],[6,7]]]
    .map(Q => bit(Q.map(P => P.map(j => mod(i+j)))));
function remainingCores() {
  certify('Chordless core', ring.map(rotation), '');
  const list = signedPrescriptions();
  check(list.length === 567, 'sign test count');
  console.log('Usable signed prescriptions', list.length);
  const fours = choose(ring,4);
  for (const [E,n] of [[[0],17], [[0,3],17], [[0,4],21], [[0,3,6],12]]) {
    const entries = new Map(fours.map(T => [T.join(''),[0n,0n]]));
    for (const [M,state,supports] of list) {
      if (E.some(i => M.includes(i) && M.includes(mod(i-1)))) continue;
      for (const [T,j] of supports) entries.get(T)[j] |= state;
    }
    const marks = fours.filter(T => admissible(E,T));
    check(marks.length === n, 'interval bounds for '+E);
    const requests = marks.map(T => entries.get(T.join('')));
    // If the sole tip is 0, shifts 2 and 4 put it at local site 7 or 5.
    if (E.length === 1) {
      const extra = family.filter(S => !requests.some(request => works(request,S)));
      check(extra.length === 8, 'one-ear rotations');
      console.log('Additional sets needing a one-ear rotation', extra.length);
      requests.push(rotation(2),rotation(4));
    }
    console.log('Tips', E.join(','), 'four-sets', n, 'requests', requests.length);
    certify('Other cores with ears', requests, E);
  }
}
remainingCores();
let checks = 0;
for (const [kind,n] of totals) {
  console.log(kind, n, 'cases,', n*family.length, 'checks');
  checks += n*family.length;
}
check([...totals.values()].join() === '90,144,7,1,4' && checks === 493968, 'core totals');
console.log('Acceptance checks passed', checks);

// Optional illustration. Read the word in the actual order of restoration.
// Work backwards once to choose the rotation, then follow both outcomes.
function trace(word) {
  const seq = Array.from(word,Number), suffix = [target];
  for (let j = seq.length-1; j >= 0; --j)
    suffix.unshift(preimage(seq[j],suffix[0]));
  const i = ring.find(i => works(rotation(i),suffix[0]));
  check(i !== undefined, 'no usable rotation');
  console.log('Chordless core, rotation', i, 'restorations', word);
  for (const outcome of rotation(i)) {
    let Q = states.find(P => bit(P) === outcome);
    const path = [key(Q)];
    for (const [j,k] of seq.entries()) {
      Q = extend(Q,k).find(P => bit(P) & suffix[j+1]);
      check(Q, 'trace step');
      path.push(key(Q));
    }
    check(bit(Q) & target, 'final state');
    console.log(path.join(' -> '));
  }
}
const args = process.argv.slice(2);
if (args.length) {
  check(args.length === 2 && args[0] === '--trace' && /^[0-8]+$/.test(args[1]),
        'Usage: node check.mjs [--trace WORD] where WORD uses digits 0 to 8');
  trace(args[1]);
}
