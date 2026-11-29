"""Exhaust the sliding-window maps over primitive binary fields of orders 1–4."""


def mul_x(value, degree, modulus):
    value <<= 1
    return value ^ modulus if value >> degree else value


def verify(degree, modulus):
    size = 1 << degree
    times_x = [mul_x(x, degree, modulus) for x in range(size)]
    cycle = []
    x = 1
    for _ in range(size - 1):
        cycle.append(x)
        x = times_x[x]
    assert x == 1 and set(cycle) == set(range(1, size))

    orbits = []
    for x in range(size):
        directions = []
        for _ in range(degree):
            directions.append(x)
            x = times_x[x]
        orbits.append(directions)

    valid = linear = ideal = recurrence = 0
    nonlinear_example = None
    for mask in range(0, 1 << size, 2):
        table = [mask >> x & 1 for x in range(size)]
        windows = [sum(table[y] << j for j, y in enumerate(row)) for row in orbits]
        constant_directions = [u for u in range(1, size)
                               if all(windows[x ^ u] ^ windows[x] == windows[u]
                                      for x in range(size))]
        scalar_linear = all(table[x] == sum(table[1 << j] * (x >> j & 1)
                                            for j in range(degree)) % 2
                            for x in range(size))
        assert len(constant_directions) == (size - 1 if scalar_linear else 0)
        if len(set(windows)) != size:
            continue
        valid += 1
        linear += scalar_linear
        word = [table[x] for x in cycle]
        distance = [sum(a != b for a, b in zip(word, word[lag:] + word[:lag]))
                    for lag in range(1, len(word))]
        is_ideal = all(d == size // 2 for d in distance)
        ideal += is_ideal
        has_recurrence = any(
            all(((rule & windows[x]).bit_count() % 2) == table[times_x[orbits[x][-1]]]
                for x in cycle)
            for rule in range(size)
        )
        recurrence += has_recurrence
        assert has_recurrence == is_ideal
        if nonlinear_example is None and not scalar_linear:
            first_failure = next((lag for lag, d in enumerate(distance, 1) if d != size // 2), None)
            nonlinear_example = ''.join(map(str, word)), first_failure
    print(f'n={degree} filters={1 << (size - 1)} window={valid} linear_filter={linear} '
          f'ideal={ideal} recurrence={recurrence} example={nonlinear_example}')


if __name__ == '__main__':
    for order, polynomial in [(1, 0b11), (2, 0b111), (3, 0b1011), (4, 0b10011)]:
        verify(order, polynomial)
