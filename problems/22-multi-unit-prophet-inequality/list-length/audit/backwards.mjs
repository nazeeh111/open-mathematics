// Second check of the one-choice comparison. Absence of a maximizing
// label on the chosen path is immaterial. A positive residual suffices.
const S = 10n ** 32n;

function test(draws, entries) {
    const n=BigInt(draws), L=BigInt(entries);
    const power = Array.from({length: entries+2}, (_, i) => BigInt(i)**n);
    const K=power[entries], J=power[entries+1];
    // A = floor(S sum_{s=1}^{n-1} ((L-1)/L)^s).
    const total = (L-1n)*K-L*power[entries-1];
    const A = S*total / K;
    const diff = K*(L*J-(L+1n)*K) - J*total;
    if (diff <= 0n) throw Error('increment');
    let worst=0n;
    // Scan the entire grid. Test the defining interpolation inequality,
    // without using the shape of the cost or locating stationary points.
    for (let j=1; j<entries; j++) {
        const i=BigInt(j);
        const err=K*(i*power[j+1]+(L-i)*power[j])-L*J*power[j];
        const value=total*err-diff*L*power[j];
        if (value>worst) worst=value;
    }
    const den=diff*L*K;
    const price=(S*worst+den-1n)/den;
    let budget=A-price;
    // Work backwards, rounding down. This computes a feasible value of
    // N_L(y) - (price/S)*D(y), in units of 1/S.
    for (let t=1; t<draws; t++) {
        if (budget<=0n) throw Error('no room');
        const slope=budget*(K/L);
        let lo=1,hi=entries-1;
        while (lo<hi) {
            const j=(lo+hi)>>1;
            if ((power[j+1]-power[j])*S<=slope) lo=j+1;
            else hi=j;
        }
        const left=BigInt(lo)*slope-S*power[lo];
        if (left<0n) throw Error('infeasible');
        budget=left/K-price;
    }
    if (budget<=0n) throw Error('pair '+[draws,entries]);
    return budget;
}

let pairs=0, minimum=S, where;
for (let n=2;n<=95;n++) {
    for (let L=3;L<50*n;L++) {
        if (5*n>=8*L || (n>=5 && 8*n<=L)) continue;
        const b=test(n,L);
        if (b<minimum) { minimum=b; where=[n,L]; }
        pairs++;
    }
    if (n%10===0) console.log('through',n,'pairs',pairs);
}
console.log('pairs',pairs,'least residual in 10^-32 units',String(minimum),'at',where.join(' '));
