/* The two-row interval algorithm for the interactive page.
   A reversed entry uses the same half-open interval [i,j), read backwards.
   Each true entry records one rule plus references to its children. */
const TwoRows = (() => {
  'use strict';
  const TOP = -1, BOTTOM = -2;
  const ray = c => c === 'N' || c === 'S';
  const require = (ok,why) => { if (!ok) throw new Error(why); };

  function encode(word, west = '1') {
    let a = '', b = '';
    for (const c of word) {
      const major = Number(west) ^ Number(c === 'W');
      a += String(major ^ Number(c === 'N')) + west;
      b += String(major ^ Number(c === 'S'));
      west = String(major ^ Number(c === 'E'));
    }
    return a + west + b;
  }

  function decode(bits) {
    const n = (bits.length+2)/3;
    const seam = i => bits[2*i+Number(i<n-1)];
    let word = '';
    for (let c = 0; c < n-1; c++) {
      const roles = bits[2*c] + seam(c+1) + bits[2*n-1+c] + seam(c);
      const count = [...roles].filter(a => a === '1').length;
      if (!(count & 1)) return {error:'parity', at:c, roles, count};
      word += 'NESW'[roles.indexOf(count === 1 ? '1' : '0')];
    }
    return {word};
  }

  function boundary(word) {
    let sign = true, out = '', back = '';
    for (const letter of word) {
      const x = ray(letter) ? letter : (letter === 'E') === sign ? 'C' : 'R';
      out += x;
      back = (x === 'C' ? 'R' : x === 'R' ? 'C' : x) + back;
      if (!ray(letter)) sign = !sign;
    }
    return 'R' + out + 'R' + back;
  }

  function analyze(word) {
    const ring = boundary(word), m = ring.length;
    const t = ring + ring, d = t.length;
    const height = [0], signed = [0];
    for (let i = 0; i < d; ++i) {
      const w = (t[i] === 'N') - (t[i] === 'S');
      height.push(height[i] + (t[i] === 'C') - (t[i] === 'R'));
      signed.push(signed[i] + (height[i] % 2 === 0 ? w : -w));
    }
    const matrix = () => Array.from({length:d+1}, () => Array(d+1).fill(null));
    const caps = [matrix(),matrix()], upper = matrix(), floor = matrix();
    const zero = (i,j) => signed[i] === signed[j];

    function cap(i,j,rev) {
      const n = j-i;
      const ix = k => rev ? j-1-k : i+k;
      const letter = k => t[ix(k)];
      const get = (l,r,flip = 0) => rev
        ? caps[rev ^ flip][j-r][j-l] : caps[rev ^ flip][i+l][i+r];
      const balanced = (l,r) => rev ? zero(j-r,j-l) : zero(i+l,i+r);
      function node(k,a = null,b = null,pair = null) {
        return {i,j,rev,at:ix(k),a,b,pair};
      }
      if (n === 1) return letter(0) === 'C' ? node(0) : null;
      if (ray(letter(n-1))) {
        if (get(0,n-1)) return node(n-1,get(0,n-1));
        if (letter(0) === letter(n-1) && zero(i,j) && get(1,n-1)) {
          return node(0,get(1,n-1),null,ix(n-1));
        }
      }
      for (let k = 1; k < n-1; ++k) {
        if (letter(k) === 'R' && balanced(k+1,n) && get(0,k) && get(k+1,n)) {
          return node(k,get(0,k),get(k+1,n));
        }
        if (letter(n-1) === 'R' && balanced(k,n-1) && get(0,k) && get(k,n-1,1)) {
          return node(n-1,get(0,k),get(k,n-1,1));
        }
        if (letter(0) === 'R' && zero(i,j) && get(1,k+1,1) && get(k+1,n)) {
          return node(0,get(1,k+1,1),get(k+1,n));
        }
      }
      return null;
    }

    function exterior(i,j,lower) {
      const rest = lower ? floor : upper;
      if (ray(t[i]) && rest[i+1][j]) return {at:i,next:i+1};
      for (let k = i+2; k <= j; ++k) {
        if (!rest[k][j]) continue;
        const a = caps[lower][i][k-1];
        if (t[k-1] === 'R' && a && (!lower || zero(i,k-1))) {
          return {at:k-1,child:a,next:k};
        }
        const b = caps[1-lower][i+1][k];
        if (t[i] === 'R' && b && (!lower || zero(i+1,k))) {
          return {at:i,child:b,next:k};
        }
      }
      return null;
    }

    for (let i = 0; i <= d; ++i) upper[i][i] = floor[i][i] = true;
    for (let size = 1; size < m; ++size) {
      for (let i = 0, j = size; j <= d; ++i, ++j) {
        if (height[j]-height[i] === 1) {
          caps[0][i][j] = cap(i,j,0);
          caps[1][i][j] = cap(i,j,1);
        } else if (height[j] === height[i]) {
          upper[i][j] = exterior(i,j,0);
          floor[i][j] = exterior(i,j,1);
        }
      }
    }
    const cuts = [];
    let starts = 0;
    for (let i = 0; i < m; ++i) {
      if (t[i] !== 'R' || height[i+1] % 2 === 0) continue;
      ++starts;
      for (let j = i+1; j < i+m; ++j) {
        if (t[j] === 'R' && upper[i+1][j] && floor[j+1][i+m]) cuts.push([i,j]);
      }
    }
    return {ring,upper,floor,signed,cuts,starts};
  }

  // Pair occurrences that must happen together and sort their groups.
  function schedule(n,plan) {
    const {ring,upper,floor,signed,cuts} = plan;
    const [start,stop] = cuts[0], m = ring.length;
    const station = j => Math.min(j%m,m-j%m);
    const column = k => { const r = (k-1+m)%m; return Math.min(r,m-1-r); };
    const parent = Array.from({length:n+1}, (_,i) => i);
    const root = i => { while (parent[i] !== i) i = parent[i]; return i; };
    const edges = [];
    const gap = (u,v,a,b,s) => edges.push([station(u),station(v),[a,b,s]]);
    function visit(c,at) {
      const {i,j,rev,a,b,pair} = c;
      if (pair !== null) {
        const r = root(station(c.at)), q = root(station(pair));
        require(r !== q, 'Matching cycle');
        parent[r] = q;
      }
      const s = signed[j]-signed[i];
      if (rev) gap(c.at,at,column(j),column(i),s);
      else gap(at,c.at,column(i),column(j),-s);
      if (a) visit(a,c.at);
      if (b) visit(b,c.at);
    }
    function pieces(i,end,table,bottom) {
      let prev = i-1;
      while (true) {
        const part = i === end ? {at:end} : table[i][end];
        if (bottom) gap(part.at,prev,TOP,column(i),0);
        else gap(prev,part.at,column(i),BOTTOM,0);
        if (part.child) visit(part.child,part.at);
        if (i === end) break;
        prev = part.at;
        i = part.next;
      }
    }
    pieces(start+1,stop,upper,false);
    pieces(stop+1,start+m,floor,true);
    const groups = new Map();
    for (let j = 0; j <= n; ++j) {
      const key = root(j);
      if (!groups.has(key)) groups.set(key,{points:[],before:[],after:[],wait:0,next:[]});
      groups.get(key).points.push(j);
    }
    for (const [u,v,data] of edges) {
      const a = groups.get(root(u)), b = groups.get(root(v));
      a.after.push(data); a.next.push(b);
      b.before.push(data); ++b.wait;
    }
    groups.get(root(station(start))).before.push([TOP,BOTTOM,0]);
    groups.get(root(station(stop))).after.push([TOP,BOTTOM,0]);
    const order = [...groups.values()].filter(g => !g.wait);
    for (const g of order) for (const v of g.next) if (--v.wait === 0) order.push(v);
    require(order.length === groups.size, 'Cycle in the sweep');
    return order;
  }

  function chain(edges) {
    const next = new Map(edges.map(([a,b,s]) => [a,[b,s]]));
    const lower = new Set(edges.map(e => e[1]));
    const nodes = [...next.keys()].filter(k => !lower.has(k)), values = [];
    require(nodes.length === 1, 'Disconnected gaps');
    while (next.has(nodes[nodes.length-1])) {
      const key = nodes[nodes.length-1];
      const [c,s] = next.get(key);
      next.delete(key); nodes.push(c); values.push(s);
    }
    require(values.length === edges.length, 'Bad path length');
    return {nodes,values};
  }

  // Even and odd integers name the two walls. Objects stand for
  // unoccupied points that guarantee room for a later move.
  function construct(bits,word,plan) {
    const n = word.length+1, order = [], page = [];
    const free = new Map([[TOP,[]]]);
    const blocks = cols => cols.map(i => 2*i).concat(cols.map(i => 2*i+1).reverse());
    for (const {points,before,after} of schedule(n,plan)) {
      const old = chain(before), fresh = chain(after);
      const a = old.nodes[0], b = old.nodes[old.nodes.length-1];
      const remove = old.nodes.slice(1,-1), add = fresh.nodes.slice(1,-1);
      let space = free.get(a);
      require(space.length === Math.abs(old.values[0]), 'Reserve lost');
      for (const [x] of before) free.delete(x);
      let p;
      if (!remove.length) {
        if (b !== BOTTOM) {
          p = page[b];
          for (const c of add) {
            order.splice(order.indexOf(2*b),0,2*c);
            order.splice(order.indexOf(2*b+1)+1,0,2*c+1);
          }
        } else {
          const s = fresh.values[0], block = blocks(add);
          p = (a === TOP ? 0 : page[a]) ^ (Math.abs(s)%2);
          space = [];
          for (let k = 0; k < Math.abs(s); ++k) {
            const place = {};
            space.push(place);
            if ((2*(p ^ (k%2))-1)*s < 0) block.push(place);
            else block.unshift(place);
          }
          order.splice(a === TOP ? order.length : order.indexOf(2*a)+1,0,...block);
        }
      } else if (!add.length) {
        if (b === BOTTOM) space = [];
      } else {
        const w = word[points[0]-1] === 'N' ? 1 : -1;
        p = 1-page[remove[0]];
        const block = blocks(add);
        if (space.length > Math.abs(fresh.values[0])) {
          order.splice(order.indexOf(space.shift()),1,...block);
        } else {
          const right = (1-2*p)*w > 0;
          const index = order.indexOf(2*remove[0]+Number(right))+Number(right);
          if (a !== TOP) {
            const place = {};
            space.unshift(place);
            if (right) block.push(place); else block.unshift(place);
          }
          order.splice(index,0,...block);
        }
      }
      require(space.length === Math.abs(fresh.values[0]), 'Wrong reserve length');
      for (const c of add) page[c] = p;
      for (const [x] of after) free.set(x,x === a ? space : []);
    }
    const ranks = [[],[]];
    order.filter(Number.isInteger).forEach((wall,i) => {
      const c = Math.floor(wall/2);
      ranks[(wall%2) ^ page[c]][c] = i;
    });
    if ((ranks[0][0] < ranks[1][0]) !== (bits[Number(n>1)] === '0')) {
      for (let r = 0; r < 2; ++r) ranks[r] = ranks[r].map(z => 2*n-1-z);
    }
    return ranks;
  }

  // Check the original binary input directly, without using the parser.
  function verify(bits,rows) {
    if (!/^[01]+$/.test(bits) || bits.length%3 !== 1 || rows.length !== 2) return false;
    const n = (bits.length+2)/3;
    if (!rows.every(r => r.length === n)) return false;
    if (rows.flat().length !== 2*n || !rows.flat().sort((a,b) => a-b).every((x,i) => x === i)) return false;
    const pages = [[],[],[]];
    let k = 0;
    for (let r = 0; r < 2; ++r) {
      for (let c = 0; c < n; ++c) {
        for (const [i,j,p] of [[r,c+1,c%2],[r+1,c,2]]) {
          if (i >= 2 || j >= n) continue;
          const a = rows[r][c], b = rows[i][j];
          if ((a < b) !== ((r+c)%2 === Number(bits[k++]))) return false;
          const x = Math.min(a,b), y = Math.max(a,b);
          for (const [u,v] of pages[p]) {
            if ((u<x && x<v) !== (u<y && y<v)) return false;
          }
          pages[p].push([x,y]);
        }
      }
    }
    return k === bits.length;
  }

  function solve(raw) {
    const input = raw.trim().toUpperCase();
    const isWord = /^[NESW]+$/.test(input);
    if (!isWord && !/^[01]+$/.test(input)) return {error:'alphabet'};
    if (!isWord && input.length%3 !== 1) return {error:'length'};
    const bits = isWord ? encode(input) : input, n = (bits.length+2)/3;
    if (n > 40) return {error:'width'};
    const parsed = decode(bits);
    if (parsed.error) return {...parsed,bits,n};
    const word = parsed.word, plan = analyze(word);
    const {ring,cuts,starts} = plan;
    const result = {bits,n,word,ring,starts,choices:cuts.length};
    if (!cuts.length) return result;
    const ranks = construct(bits,word,plan);
    require(verify(bits,ranks), 'Layer certificate failed');
    const [a,b] = cuts[0], w = ring+ring;
    return {...result,ranks,cut:[a,b%ring.length],u:w.slice(a+1,b),f:w.slice(b+1,a+ring.length)};
  }
  // The two possible containments in Example 1.3 and Section 4.1.
  // Reversing the two rows' comparison signs reverses each displayed list.
  function crossings({word,bits}) {
    if (!/^[NS]EW[NS]$/.test(word)) return [];
    const firstLeft = (word[0] === 'N') === (bits[1] === '1');
    const lastRight = (word[3] === 'S') === (bits[1] === '1');
    return [
      {inside:1,outside:3,page:0,row:word[0] === 'N' ? 1 : 0,
        columns:firstLeft ? [0,2,1,3] : [3,1,2,0]},
      {inside:3,outside:1,page:1,row:word[3] === 'S' ? 0 : 1,
        columns:lastRight ? [1,3,2,4] : [4,2,3,1]}
    ];
  }

  return {solve,verify,encode,crossings};
})();
if (typeof module !== 'undefined') module.exports = TwoRows;
