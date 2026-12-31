// Node.js 18+. Optional arguments are the enumerator's output directory
// and the largest width to compare. No browser dependencies.
'use strict';
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const assert = require('node:assert/strict');
const {solve,verify,encode} = require('./recognize.js');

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
