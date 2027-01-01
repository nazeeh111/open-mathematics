// Chart and certificate for a reader's own input. The browser never
// sends the input anywhere, and all text nodes are inserted as text.
(() => {
  'use strict';
  const input = document.getElementById('raw');
  const output = document.getElementById('result');
  const form = document.getElementById('trial');
  function add(parent, kind, value, style) {
    const element = document.createElement(kind);
    if (style) element.className = style;
    if (value !== null) element.textContent = value;
    parent.appendChild(element);
    return element;
  }

  function table(result) {
    const {bits, n, ranks} = result;
    const box = add(output,'div',null,'scroll-area');
    const data = add(box,'table',null,'cells');
    data.setAttribute('aria-label','Original cells and their final ranks');
    const labels = data.createTHead().insertRow();
    add(labels,'th','Column');
    for (let c = 0; c < n; ++c) add(labels,'th',c).scope = 'col';
    const body = data.createTBody();
    for (let r = 0; r < 2; ++r) {
      const row = body.insertRow();
      add(row,'th',r ? 'Bottom' : 'Top').scope = 'row';
      for (let c = 0; c < n; ++c) {
        const cell = add(row,'td',ranks[r][c],r ? 'lower' : 'upper');
        const k = r ? 2*n-1+c : 2*c;
        if (c+1 < n && bits[k] === '1') cell.classList.add('east');
        if (!r && bits[Math.min(2*c+1,2*n-2)] === '1') cell.classList.add('south');
      }
    }
  }

  const shape = (name, attr, text = null) => {
    const el = document.createElementNS('http://www.w3.org/2000/svg',name);
    for (const [key,value] of Object.entries(attr)) el.setAttribute(key,value);
    if (text !== null) el.textContent=text;
    return el;
  };

  function obstruction(result) {
    const cases = TwoRows.crossings(result);
    if (!cases.length) return;
    add(output,'p','Here is a short obstruction. Look at the ranks of the two cells in each column. Column 2 lies inside both 1 and 3. The seam forces one of those columns to enclose the other.');
    const box = add(output,'div',null,'obstruction');
    for (const {inside,outside,page,row,columns} of cases) {
      const kind = row ? 'lower' : 'upper';
      const name = row ? 'Bottom' : 'Top';
      const item = add(box,'figure',null);
      add(item,'figcaption','Column '+inside+' inside column '+outside);
      const x = i => 27+i*59;
      const labels = columns.map(c => (row ? 'Y' : 'X')+c);
      const svg = shape('svg',{viewBox:'0 0 231 92',role:'img',
        'aria-label':name+' row on page '+page+'. In order of increasing rank, '+
          labels.join(', ')+'. The first and third are joined, as are the second and fourth.'});
      item.appendChild(svg);
      svg.appendChild(shape('path',{d:'M11 58H220',class:'stem'}));
      for (const i of [0,1]) {
        const path = 'M'+x(i)+' 58C'+x(i)+' -4 '+x(i+2)+' -4 '+x(i+2)+' 58';
        svg.appendChild(shape('path',{d:path,class:'arc '+kind,'data-page':page}));
      }
      for (const [i,label] of labels.entries()) {
        svg.appendChild(shape('circle',{cx:x(i),cy:58,r:4.4,class:'dot '+kind}));
        svg.appendChild(shape('text',{x:x(i),y:82,class:'wall '+kind},label));
        if (i) svg.appendChild(shape('text',{x:x(i)-29.5,y:82,class:'col'},'<'));
      }
      add(item,'p',name+' row · '+(page ? 'odd' : 'even')+' links','small');
    }
    add(output,'p','Read from lower to higher rank. X marks a top cell and Y a bottom cell. The number is its column. In both cases the endpoints alternate on one page, forcing a crossing.','small');
  }

  function arches(parent, result) {
    const {ranks, n} = result;
    const x = i => 19+i*32;
    const w = x(2*n-1)+19, h = 48+Math.min(88,10*n);
    const box = add(parent,'div',null,'scroll-area diagram');
    const svg = shape('svg',{viewBox:'0 0 '+w+' '+(3*h+42),role:'img',
      'aria-label':'Three noncrossing pages for the ranks in the table'});
    svg.style.width = w+'px';
    box.appendChild(svg);
    for (let i = 0; i < 2*n; ++i) {
      svg.appendChild(shape('path',{d:'M'+x(i)+' '+h+' V'+(3*h),class:'guide'}));
      svg.appendChild(shape('text',{x:x(i),y:3*h+25},i));
    }
    for (let p = 0; p < 3; ++p) {
      const base = (p+1)*h;
      svg.appendChild(shape('path',{d:'M6 '+base+'H'+(w-6),class:'stem'}));
      function link(a,b,kind) {
        const d = Math.abs(b-a);
        const top = base - 9 - Math.min(9,107/(2*n-1))*d;
        const path = 'M'+x(a)+' '+base+' C'+x(a)+' '+top+' '+x(b)+' '+top+' '+x(b)+' '+base;
        svg.appendChild(shape('path',{d:path,class:'arc '+kind,'data-page':p}));
      }
      if (p === 2) {
        for (let i=0; i<n; ++i) link(ranks[0][i],ranks[1][i],'seam');
      } else {
        for (let r=0; r<2; ++r) for (let i=p; i<n-1; i+=2) {
          link(ranks[r][i],ranks[r][i+1],r ? 'lower' : 'upper');
        }
      }
      ranks.forEach((row,r) => row.forEach(k =>
        svg.appendChild(shape('circle',{cx:x(k),cy:base,r:4.4,class:'dot '+(r ? 'lower' : 'upper')}))));
    }
  }

  function detail(label,text) {
    const p = add(output,'p',null,'datum');
    add(p,'span',label);
    add(p,'code',text || 'empty');
  }
  function render(result) {
    output.replaceChildren();
    const {error,n,bits,word,ring,choices,starts,ranks,cut,u,f} = result;
    if (error) {
      const reasons = {
        alphabet:'Enter compass letters N, E, S, W or a string of zeros and ones.',
        length:'A two-row map needs 3n − 2 bits. Possible lengths begin with 1, 4, 7 and 10.',
        width:'The interactive display is limited to 40 columns. The downloadable code has no such display limit.',
        parity:'At the vertex between columns '+result.at+' and '+(result.at+1)+
          ', the north, east, south and west labels are '+result.roles+
          '. That gives '+result.count+' valleys. A valid order needs one or three.'
      };
      add(output,'h3',error === 'parity' ? 'No fold · local parity fails' : 'Check the input');
      add(output,'p',reasons[error]); return;
    }
    const size = '2 × '+n;
    add(output,'h3',ranks ? 'A valid stack for '+size : 'No stack for '+size);
    if (ranks) {
      add(output,'p','The ranks pass all '+(3*n-2)+' crease comparisons and the crossing test on each of the three pages.');
      table(result);
      add(output,'p','Rank 0 is at the bottom. Solid interior lines are mountains and dashed ones are valleys.','small');
    } else {
      add(output,'p','The local vertex checks pass. The test tries all '+starts+
        ' possible starting corners. None has a second corner with a valid parse on both sides.');
      obstruction(result);
    }
    detail('Compass',word);
    detail('Crease bits',bits);
    detail('Boundary',ring);
    if (!ranks) return;
    const count = choices === 1 ? 'Only one pair of cuts works.' : choices+' pairs of cuts work.';
    add(output,'p',count+' Read from R at position '+cut[0]+', counting from zero. The other R is at position '+cut[1]+'.');
    detail('First side U',u);
    detail('Other side F',f);
    if (n === 1) return;
    const more = add(output,'details',null);
    add(more,'summary','Inspect the three pages');
    add(more,'p','The lines show even links, odd links and the seam, from top to bottom. Read each line in increasing order of rank.','small');
    arches(more,result);
  }

  function run() {
    try {
      render(TwoRows.solve(input.value));
    } catch (err) {
      output.replaceChildren();
      add(output,'p','The order could not be checked. No verdict is available.');
      console.error(err);
    }
  }
  form.addEventListener('submit',event => { event.preventDefault(); run(); });
  form.querySelectorAll('[data-sample]').forEach(button => button.addEventListener('click',() => {
    input.value = button.dataset.sample;
    run();
  }));
  input.addEventListener('input',() => { output.replaceChildren(); });
  document.getElementById('experiment').hidden = false;
  run();
})();
