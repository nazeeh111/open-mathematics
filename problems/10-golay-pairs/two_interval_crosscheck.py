"""Independently reconstruct every reported finite sign space from physical lag rows."""
import json
from pathlib import Path
from two_intervals import selectors


def solve(k, gap):
    m = 4*k*gap+1
    support, selector = selectors(m, gap)
    a, b = support & selector, support & ~selector
    limit = support.bit_length()-1
    middle = gap//2
    sites = [i for i in range(limit+1) if support >> i & 1]

    def coordinate(i):
        block, r = divmod(i, gap)
        if r > middle:
            return gap-r, -(2*(block+1)+1)
        return r, -2*block

    sites.sort(key=coordinate)
    indices = {i:j for j,i in enumerate(sites)}
    layers = [[] for _ in range(middle+1)]
    previous = [0,0]
    edge_lists = []
    for lag in range(limit, 0, -1):
        edges = (a & (a >> lag)) | (b & (b >> lag))
        count = edges.bit_count()
        assert count % 2 == 0
        if count:
            edge_lists.append((lag, edges, count))
        # Build the complete physical equation before differencing and relabelling.
        full = ((edges ^ (edges << lag)) << 1) | (count//2 % 2)
        eq = full ^ previous[lag%2]
        previous[lag%2] = full
        vars = eq >> 1
        local = eq & 1
        while vars:
            bit = vars & -vars
            vars ^= bit
            local ^= 1 << (1 + indices[bit.bit_length()-1])
        r = lag%gap
        layers[min(r,gap-r)].append(local)

    pivots = {}
    for layer in layers:
        for row in layer:
            while row > 1:
                variables = row & ~1
                bit = variables & -variables
                if bit not in pivots:
                    pivots[bit] = row
                    break
                row ^= pivots[bit]
            if row == 1:
                return -1, 0

    # Lowest-column pivots express this variable using only higher columns.
    forms = [0]*m
    free = 0
    for j in reversed(range(m)):
        bit = 1 << (j+1)
        if bit not in pivots:
            free += 1
            forms[j] = 1 << free
            continue
        row = pivots[bit] ^ bit
        result = row & 1
        variables = row >> 1
        while variables:
            term = variables & -variables
            variables ^= term
            result ^= forms[term.bit_length()-1]
        forms[j] = result
    generators = [0]*(free+1)
    for i, form in zip(sites, forms):
        while form:
            term = form & -form
            form ^= term
            generators[term.bit_length()-1] |= 1 << i
    edge_lists.sort(key=lambda record: record[2])
    negative = generators[0]
    hits = 0
    for index in range(1 << free):
        if index:
            negative ^= generators[(index & -index).bit_length()]
        for lag, edges, count in edge_lists:
            left = negative & edges
            right = (negative >> lag) & edges
            unequal = left.bit_count()+right.bit_count()-2*(left & right).bit_count()
            if 2*unequal != count:
                break
        else:
            hits += 1
    return free, hits


if __name__ == '__main__':
    receipt = Path(__file__).parent/'certificates/two-interval-rigidity.jsonl'
    for line in receipt.read_text().splitlines():
        item = json.loads(line)
        total = 0
        for y, dimension in item['finite_sign_spaces']:
            assert solve(item['k'],y) == (dimension,0)
            total += 1 << dimension
        assert total == item['assignments']
        print(item['k'], len(item['finite_sign_spaces']), total, 'zero hits', flush=True)
