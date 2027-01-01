"""Popular restrictions, using one data set and an exact leaf-budget search.

A word is an n-bit integer. A face (fixed, value) means x & fixed == value.
Splits use one-bit masks. The output has the form (bit, low, high) or 0 or 1.
"""

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import islice
from math import ceil
from typing import Callable, Iterable, TypeAlias

Tree: TypeAlias = int | tuple[int, "Tree", "Tree"]
Face: TypeAlias = tuple[int, int]
Row: TypeAlias = tuple[int, int, int]  # word, label, mask of changing bits
Choice: TypeAlias = int | tuple[int, int]  # label, or (split, left leaf count)
Table: TypeAlias = dict[Face, dict[int, tuple[int, Choice]]]
ROOT = (0, 0)


@dataclass(frozen=True)
class Bounds:
    depth: int
    m: int
    tau: Fraction
    eta: Fraction
    examples: int
    state_cap: int


@dataclass
class Counts:
    rows: int
    queries: int
    states: int = 1
    row_tests: int = 0
    bit_terms: int = 0
    weak: int = 0
    unpopular: int = 0
    splits: int = 0
    dp_entries: int = 0
    dp_trials: int = 0


@dataclass
class Result:
    tree: Tree
    leaves: int
    estimated_cost: Fraction
    sample_error: Fraction
    capped: bool
    counts: Counts
    bounds: Bounds
    admitted: dict[Face, list[int]] = field(repr=False)


def _integer(name: str, value: int, minimum: int) -> None:
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer at least {minimum}")


def _log(x: int | Fraction) -> int:
    """Ceiling of the base-two logarithm for x >= 1."""
    return (ceil(x) - 1).bit_length()


def bounds(n: int, s: int, r: int, epsilon: Fraction, *,
           m: int | None = None, state_cap: int | None = None) -> Bounds:
    """Return the parameters, including the theoretical IID count. Draw nothing."""
    _integer("n", n, 0)
    _integer("s", s, 1)
    _integer("r", r, 1)
    if r > s:
        raise ValueError("r must be at most s")
    if not isinstance(epsilon, Fraction) or not 0 < epsilon < 1:
        raise ValueError("epsilon must be a Fraction strictly between 0 and 1")
    if epsilon.denominator.bit_count() != 1:
        raise ValueError("epsilon must be dyadic")

    D = _log(16 * s / epsilon)
    if m is None:
        m = min(D, _log(64 * r * D / epsilon))
    _integer("m", m, 0)
    if m > D:
        raise ValueError("m exceeds the depth bound")
    L = _log(128 * D * D / epsilon)
    # Count reached faces via the last admitted split, including all children.
    R = min(D, 4 * (m + 2))
    exponent = 27 * D + R + 1 + 2 * R * L
    cap = 1 + ((2 * n * n) << exponent)
    if state_cap is not None:
        _integer("state_cap", state_cap, 1)
        cap = min(cap, state_cap)
    examples = 64 * (n + 1) << (16 * D) if n else 1
    return Bounds(D, m, epsilon / (32 * D), Fraction(1, 1 << (8 * D)),
                  examples, cap)


def _word(x: int, n: int) -> int:
    _integer("word", x, 0)
    if x.bit_length() > n:
        raise ValueError("word exceeds the given dimension")
    return x


def _label(y: int) -> int:
    if type(y) not in (bool, int) or y not in (0, 1):
        raise ValueError("expected a Boolean label")
    return int(y)


def learn_unate(n: int, examples: Iterable[tuple[int, int]], *,
                s: int, r: int, epsilon: Fraction, m: int | None = None,
                state_cap: int | None = None) -> Result:
    """Use labeled words alone. The target's unate orientations may be unknown."""
    params = bounds(n, s, r, epsilon, m=m, state_cap=state_cap)
    if not n:
        examples = islice(examples, 1)
    rows = [(_word(x, n), _label(y), 0) for x, y in examples]
    return _search(n, rows, s, params, paired=False)


def learn_paired(n: int, words: Iterable[int], label: Callable[[int], int], *,
                 s: int, r: int, epsilon: Fraction, m: int | None = None,
                 state_cap: int | None = None) -> Result:
    """For any Boolean target, query each supplied word and its n neighbors."""
    params = bounds(n, s, r, epsilon, m=m, state_cap=state_cap)
    inputs = [_word(x, n) for x in words] if n else [0]
    rows = []
    for x in inputs:
        y = _label(label(x))
        changing = 0
        for j in range(n):
            bit = 1 << j
            if _label(label(x ^ bit)) != y:
                changing |= bit
        rows.append((x, y, changing))
    return _search(n, rows, s, params, paired=True)


def predict(tree: Tree, word: int) -> int:
    """Evaluate a returned tree."""
    while isinstance(tree, tuple):
        bit, low, high = tree
        tree = high if word & bit else low
    return tree


def _children(face: Face, bit: int) -> tuple[Face, Face]:
    fixed, value = face
    return (fixed | bit, value), (fixed | bit, value | bit)


def _statistics(rows: list[Row], face: Face, free: list[int],
                paired: bool, counts: Counts) -> tuple[int, dict[int, int]]:
    """Return the number of positives and the estimated masses times N."""
    fixed, value = face
    positive = 0
    sums = dict.fromkeys(free, 0)
    counts.row_tests += len(rows)
    for x, y, changing in rows:
        if x & fixed != value:
            continue
        positive += y
        counts.bit_terms += len(free)
        if paired:
            for bit in free:
                sums[bit] += bool(changing & bit)
        elif y:
            for bit in free:
                sums[bit] += 2 if x & bit else -2
    return positive, {bit: abs(v) for bit, v in sums.items()}


def _search(n: int, rows: list[Row], s: int, params: Bounds,
            paired: bool) -> Result:
    N = len(rows)
    if not N:
        raise ValueError("at least one observation is required")
    counts = Counts(N, N * (n + 1) if paired else 0)
    height = min(params.depth, n)
    tau = params.tau
    admitted: dict[Face, list[int]] = {ROOT: []}
    constants: dict[Face, tuple[int, int]] = {}
    queue = deque([ROOT])

    def finish(tree: Tree, leaves: int, cost: int, capped: bool) -> Result:
        misses = sum(predict(tree, x) != y for x, y, _ in rows)
        return Result(tree, leaves, Fraction(cost, N << height),
                      Fraction(misses, N), capped, counts, params, admitted)

    while queue:
        face = queue.popleft()
        fixed, _ = face
        d = fixed.bit_count()
        free = [1 << j for j in range(n) if not fixed & (1 << j)] if d < height else []
        positive, mass = _statistics(rows, face, free, paired, counts)
        if face == ROOT:
            global_mass = mass

        # Store the contribution to the root with common denominator N * 2^height.
        # A depth-d leaf has uniform weight 2^-d, regardless of its sample size.
        ones = min(N, positive << d)
        constants[face] = (min(ones, N - ones) << (height - d), int(2 * ones > N))
        for bit, p in mass.items():
            influence = min(N, p << d)
            if 4 * influence * tau.denominator < 3 * N * tau.numerator:
                counts.weak += 1
                continue
            if params.m < params.depth and p << (params.m + 1) < global_mass[bit]:
                counts.unpopular += 1
                continue
            new = [child for child in _children(face, bit) if child not in admitted]
            if len(admitted) + len(new) > params.state_cap:
                cost, label = constants[ROOT]
                return finish(label, 1, cost, capped=True)
            admitted[face].append(bit)
            counts.splits += 1
            for child in new:
                admitted[child] = []
                counts.states += 1
                queue.append(child)

    # Breadth-first insertion guarantees that this order visits children first.
    # Keep the best choice for every attainable exact size up to s.
    table: Table = {}
    for face in reversed(admitted):
        best: dict[int, tuple[int, Choice]] = {1: constants[face]}
        for bit in admitted[face]:
            low, high = _children(face, bit)
            for a, (left, _) in table[low].items():
                for b, (right, _) in table[high].items():
                    counts.dp_trials += 1
                    k = a + b
                    if k <= s and (k not in best or left + right < best[k][0]):
                        best[k] = (left + right, (bit, a))
        table[face] = best
        counts.dp_entries += len(best)
    root = table[ROOT]
    size = min(root, key=lambda k: (root[k][0], k))
    return finish(_emit(table, size), size, root[size][0], capped=False)


def _emit(table: Table, size: int) -> Tree:
    """Write every occurrence, including equal subtrees, without recursion."""
    stack: list[int | tuple[Face, int]] = [(ROOT, size)]
    built: list[Tree] = []
    while stack:
        item = stack.pop()
        if isinstance(item, int):  # join the most recent pair of child trees
            high = built.pop()
            low = built.pop()
            built.append((item, low, high))
            continue
        face, k = item
        choice = table[face][k][1]
        if isinstance(choice, int):
            built.append(choice)
        else:
            bit, a = choice
            low, high = _children(face, bit)
            stack.extend((bit, (high, k - a), (low, a)))
    return built[0]
