// Node.js 18+. Optional arguments are the enumerator's output directory
// and the largest width to compare. No browser dependencies.
'use strict';
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const assert = require('node:assert/strict');
const {solve,verify,encode,crossings} = require('./recognize.js');

// Check the illustrations using the raw comparisons. Keep seam arches
// noncrossing and both links of each single step noncrossing. Do not
// impose the cross-step test that the proposed illustration must prove.
function forcedOrders(bits) {
  const r = Array(10).fill(-1), needs = Array.from(r, () => []);
  let k = 0;
  for (let i = 0; i < 10; i++) {
    const col = i%5, row = Number(i>=5);
    for (const j of [col<4 ? i+1 : -1, !row ? i+5 : -1]) {
      if (j<0) continue;
      if ((row+col)%2 === Number(bits[k++])) needs[j].push(i);
      else needs[i].push(j);
    }
  }
  assert.equal(k,bits.length);
  const between = (x,a,b) => Math.min(a,b)<x && x<Math.max(a,b);
  const crosses = (a,b,c,d) => between(r[c],r[a],r[b])!==between(r[d],r[a],r[b]);
  const out = [];
  function place(rank) {
    if (rank<10) {
      for (let i=0; i<10; i++) if (r[i]<0 && needs[i].every(j => r[j]>=0)) {
        r[i] = rank; place(rank+1); r[i] = -1;
      }
      return;
    }
    for (let a=0; a<4; a++) {
      for (let b=a+1; b<5; b++) if (crosses(a,a+5,b,b+5)) return;
      if (crosses(a,a+1,a+5,a+6)) return;
    }
    out.push(r.slice());
  }
  place(0);
  return out;
}

function checkObstruction(bits) {
  const result = solve(bits);
  const cases = crossings(result);
  assert.equal(cases.length,2);
  assert.equal(result.choices,0);
  const orders = forcedOrders(bits);
  let count=0;
  for (const {inside,outside,page,row,columns} of cases) {
    const relevant = orders.filter(r =>
      Math.min(r[outside],r[outside+5]) < Math.min(r[inside],r[inside+5]) &&
      Math.max(r[inside],r[inside+5]) < Math.max(r[outside],r[outside+5]));
    assert.ok(relevant.length);
    count += relevant.length;
    for (const i of [0,1]) {
      const a = columns[i], b = columns[i+2];
      assert.equal(Math.abs(a-b),1);
      assert.equal(Math.min(a,b)%2,page);
    }
    for (const r of relevant) {
      const ranks = columns.map(c => r[5*row+c]);
      assert.equal(new Set(ranks).size,4);
      assert.deepEqual(ranks,ranks.slice().sort((x,y) => x-y));
    }
  }
  assert.equal(count,orders.length);
}
for (const a of 'NS') for (const b of 'NS') for (const west of '01')
  checkObstruction(encode(a+'EW'+b,west));
assert.deepEqual(crossings(solve('ENWS')),[]);
console.log('Checked both crossing diagrams for eight assignments.');

assert.deepEqual(solve('ENWS').ranks,[[4,3,5,0,9],[1,2,6,7,8]]);
assert.deepEqual(solve('1110101111010'),solve('ENWS'));
assert.deepEqual(solve('WS').cut,[3,1]);
assert.equal(solve('ENEN').f,'NCNR');
assert.equal(solve('ENEN').choices,4);
assert.equal(solve('NENWS').choices,1);
for (const x of ['NEWS','0000010001001','1000010000001','0000010100011101001']) {
  assert.equal(solve(x).choices,0);
}
assert.equal(solve('0000').error,'parity');
assert.equal(solve('11').error,'length');
assert.equal(solve('0Z').error,'alphabet');
assert.equal(solve(' ' ).error,'alphabet');
assert.equal(solve('S'.repeat(40)).error,'width');
assert.deepEqual(solve('0').ranks,[[0],[1]]);
assert.deepEqual(solve('1').ranks,[[1],[0]]);
for (const x of ['E','W','S','N']) {
  const answer = solve(x.repeat(39));
  assert.equal(verify(answer.bits,answer.ranks),true);
}
console.log('All examples and the 40-column display limit passed.');

const directory = process.argv[2], limit = +(process.argv[3] || 7);
assert.ok(limit > 0 && limit <= 11 && Number.isInteger(limit));
if (directory) for (let n = 1; n <= limit; ++n) {
  const list = readFileSync(join(directory,'orders'+n),'utf8').split('\n');
  assert.equal(list.pop(),'');
  const expected = new Set(list);
  assert.equal(list.length,expected.size);
  let accepted = 0;
  for (let k = 0; k < 4**(n-1); ++k) {
    let word = '';
    for (let i = 0; i < n-1; ++i) word += 'NESW'[(k >> (2*i)) & 3];
    const result = solve(encode(word,String(k%2)));
    assert.equal(result.word,word);
    assert.equal(!!result.ranks,expected.has(word),word);
    if (!result.ranks) continue;
    const {bits,ranks,ring,cut,u,f} = result;
    const [a,b] = cut;
    assert.equal((ring+ring).slice(a,a+ring.length),'R'+u+'R'+f);
    assert.equal((a+1+u.length)%ring.length,b);
    assert.equal(verify(bits,ranks),true);
    assert.equal(verify(bits,[ranks[0],ranks[0]]),false);
    const changed = String(1-Number(bits[0])) + bits.slice(1);
    assert.equal(verify(changed,ranks),false);
    ++accepted;
  }
  assert.equal(accepted,expected.size);
  console.log('n=%d checked=%d accepted=%d',n,4**(n-1),accepted);
}
