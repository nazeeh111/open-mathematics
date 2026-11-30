"""Count independent complementary minors for the elementary-kernel bound."""


def matchable(rows):
    """For every row subset, the column subsets admitting a perfect matching."""
    result = [{0}]
    for mask in range(1, 1 << len(rows)):
        row = mask & -mask
        available = rows[row.bit_length() - 1]
        endings = set()
        for cols in result[mask ^ row]:
            choices = available & ~cols
            while choices:
                column = choices & -choices
                endings.add(cols | column)
                choices ^= column
        result.append(endings)
    return result


def ranks(rows):
    full = (1 << len(rows)) - 1
    red, blue = matchable(rows), matchable([full ^ row for row in rows])
    counts = [0] * (len(rows) + 1)
    for mask, red_cols in enumerate(red):
        blue_cols = blue[full ^ mask]
        counts[mask.bit_count()] += sum(full ^ j in blue_cols for j in red_cols)
    return counts


def masks():
    for mask in range(1, 511):
        rows = [((mask << i) | (mask >> (9 - i))) & 511 for i in range(9)]
        if min(rows) == mask:
            yield rows


def main():
    lows = [0] * 12
    evidence = [None] * 12
    for rows in masks():
        red_size = sum(r.bit_count() for r in rows)
        for k, rank in enumerate(ranks(rows)):
            if k == 0 or k == 9:
                continue
            blue_degree = 9 - k
            for layer, cost in [
                (12 - blue_degree, 81 - red_size),
                (blue_degree - 1, red_size + 1),
            ]:
                n = (rank + cost - 1) // cost
                if n > lows[layer]:
                    lows[layer] = n
                    evidence[layer] = (k, rank, cost, rows)
    print("layer  lower bound  (red degree, flattening rank, cost, red row masks)")
    for j, n in enumerate(lows):
        print(j, n, evidence[j])
    print("sum", sum(lows))


if __name__ == "__main__":
    main()
