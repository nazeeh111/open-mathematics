"""Learning a small decision tree from labeled batches or paired queries.

Words and sets of bits are integer masks. A face (pins, value) contains x
when x & pins == value. A test uses a one-bit mask. Leaves are 0 and 1.
"""

from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, field, fields
from fractions import Fraction
from math import ceil
from typing import TypeAlias, TypeVar

Tree: TypeAlias = int | tuple[int, "Tree", "Tree"]
Face: TypeAlias = tuple[int, int]
Row: TypeAlias = tuple[int, int, int]  # word, label, residual or changing-bit mask
Choice: TypeAlias = int | tuple[int, int]  # leaf label or (test, left leaf count)
Table: TypeAlias = dict[Face, dict[int, tuple[int, Choice]]]
ROOT = (0, 0)
C = 1 << 20


@dataclass(frozen=True)
class Bounds:
    n: int
    s: int
    r: int
    epsilon: Fraction
    D: int
    L: int
    m: int
    tau: Fraction
    Q: int
    R: int
    a: int
    K: int = field(repr=False)
    M: int
    goals: tuple[Fraction, ...]
    samples: tuple[int, ...]
    experimental: bool


@dataclass
class Counts:
    rows: int
    queries: int
    states: int = 0
    row_tests: int = 0
    bit_terms: int = 0
    intersections: int = 0
    prior_terms: int = 0
    weak: int = 0
    early_dropped: int = 0
    late_dropped: int = 0
    splits: int = 0
    dp_entries: int = 0
    dp_trials: int = 0
    written: int = 0


@dataclass
class Stage:
    rho: Fraction
    tree: Tree
    leaves: int
    mistakes: int
    counts: Counts
    root_votes: dict[int, Fraction] = field(repr=False)
    admitted: dict[Face, list[int]] = field(repr=False)

    @property
    def sample_error(self) -> Fraction:
        return Fraction(self.mistakes, self.counts.rows)


@dataclass
class Result:
    bounds: Bounds
    stages: tuple[Stage, ...]

    @property
    def tree(self) -> Tree:
        return self.stages[-1].tree

    @property
    def leaves(self) -> int:
        return self.stages[-1].leaves

    @property
    def counts(self) -> Counts:
        return Counts(*(sum(getattr(stage.counts, f.name) for stage in self.stages)
                        for f in fields(Counts)))


def _integer(name: str, x: int, minimum: int) -> int:
    if type(x) is not int or x < minimum:
        raise ValueError(f"{name} must be an integer at least {minimum}")
    return x


def _log(x: int | Fraction) -> int:
    """Ceiling of the binary logarithm, for x >= 1."""
    return (ceil(x) - 1).bit_length()


def bounds(n: int, s: int, r: int, epsilon: Fraction, *,
           sample_sizes: int | Sequence[int] | None = None,
           early_levels: int | None = None, face_cap: int | None = None,
           direction_cap: int | None = None) -> Bounds:
    """Plan the batches without drawing them. Overrides are for experiments.

    The paired learner uses only the last goal and sample size.
    """
    _integer("n", n, 0)
    _integer("s", s, 1)
    _integer("r", r, 1)
    if r > s:
        raise ValueError("r must be at most s")
    if not isinstance(epsilon, Fraction) or not 0 < epsilon < 1:
        raise ValueError("epsilon must be a Fraction strictly between 0 and 1")
    T = _log(1 / epsilon)
    if T > n + 1:
        T = n + 1
        epsilon = Fraction(1, 1 << T)
    D = _log(16 * s / epsilon)
    L = _log(128 * D * D / epsilon)
    m = min(D, _log(64 * r * D / epsilon))
    tau = epsilon / (32 * D)
    Q = _log(96 * (n + 1) ** 3)
    R = min(D, 4 * (m + 2))
    a = max(0, D - 3 * m)
    K = 1 << (27 * D + R + 1 + 2 * R * L)
    M = ceil(2 * D / tau)
    goals = tuple(epsilon * (1 << j) for j in reversed(range(T)))

    if sample_sizes is None:
        samples = tuple(ceil(C * s * Q / rho) for rho in goals) if n else (1,)
    elif type(sample_sizes) is int:
        samples = (sample_sizes,) * T
    elif isinstance(sample_sizes, Sequence) and len(sample_sizes) == T:
        samples = tuple(sample_sizes)
    else:
        raise ValueError("supply one sample size or one per goal")
    for size in samples:
        _integer("sample size", size, 1)
    if not n and samples != (1,):
        raise ValueError("dimension zero uses exactly one observation")
    if early_levels is not None:
        a = _integer("early_levels", early_levels, 0)
        if a > D:
            raise ValueError("early_levels exceeds the depth bound")
    if face_cap is not None:
        K = min(K, _integer("face_cap", face_cap, 1))
    if direction_cap is not None:
        M = min(M, _integer("direction_cap", direction_cap, 1))
    overrides = (sample_sizes, early_levels, face_cap, direction_cap)
    return Bounds(n, s, r, epsilon, D, L, m, tau, Q, R, a, K, M, goals, samples,
                  any(x is not None for x in overrides))


TItem = TypeVar("TItem")


def _exact(items: Iterable[TItem], size: int, name: str) -> Iterator[TItem]:
    it = iter(items)
    for _ in range(size):
        try:
            item = next(it)
        except StopIteration:
            raise ValueError(f"too few {name}") from None
        yield item
    end = object()
    if next(it, end) is not end:
        raise ValueError(f"too many {name}")


def _word(x: int, n: int) -> int:
    if _integer("word", x, 0).bit_length() > n:
        raise ValueError("word exceeds the given dimension")
    return x


def _label(y: int) -> int:
    if type(y) not in (int, bool) or y not in (0, 1):
        raise ValueError("expected a Boolean label")
    return int(y)


def predict(tree: Tree, word: int) -> int:
    while isinstance(tree, tuple):
        bit, low, high = tree
        tree = high if word & bit else low
    return tree


def learn_unate(plan: Bounds, batches: Iterable[Iterable[tuple[int, int]]]) -> Result:
    """Use one fresh batch of labeled words per goal, with no oracle calls."""
    history = []
    h: Tree = 0
    for j, batch in enumerate(_exact(batches, len(plan.goals), "batches")):
        rows = []
        for x, y in _exact(batch, plan.samples[j], "examples"):
            x, y = _word(x, plan.n), _label(y)
            rows.append((x, y, y - predict(h, x)))
        stage = _stage(plan, plan.goals[j], rows, _positive_leaves(h))
        history.append(stage)
        h = stage.tree
    return Result(plan, tuple(history))


def learn_paired(plan: Bounds, centers: Iterable[int], label: Callable[[int], int]) -> Result:
    """For any Boolean target, query each supplied center and all its neighbors."""
    # Fix the whole query schedule before the first call, even for a generator.
    rows = [(_word(x, plan.n), 0, 0) for x in _exact(centers, plan.samples[-1], "centers")]
    for j, (x, _, _) in enumerate(rows):
        y = _label(label(x))
        changing = 0
        for i in range(plan.n):
            bit = 1 << i
            if _label(label(x ^ bit)) != y:
                changing |= bit
        rows[j] = (x, y, changing)
    return Result(plan, (_stage(plan, plan.goals[-1], rows, None),))


def _children(face: Face, bit: int) -> tuple[Face, Face]:
    pins, value = face
    return (pins | bit, value), (pins | bit, value | bit)


def _positive_leaves(tree: Tree) -> list[Face]:
    leaves = []
    stack = [(tree, ROOT)]
    while stack:
        node, face = stack.pop()
        if isinstance(node, int):
            if node:
                leaves.append(face)
        else:
            bit, low, high = node
            left, right = _children(face, bit)
            stack.extend(((low, left), (high, right)))
    return leaves


def _statistics(rows: list[Row], prior: list[Face] | None, face: Face,
                free: list[int], counts: Counts) -> tuple[tuple[int, int], dict[int, Fraction]]:
    """Return (leaf mistakes, label) and estimated joint pivotal masses."""
    pins, value = face
    total = ones = 0
    sums = dict.fromkeys(free, 0)
    counts.row_tests += len(rows)
    for x, y, signal in rows:
        if x & pins != value:
            continue
        total += 1
        ones += y
        if not signal:
            continue
        counts.bit_terms += len(free)
        if prior is None:
            for bit in free:
                sums[bit] += bool(signal & bit)
        else:
            for bit in free:
                sums[bit] += (2 if x & bit else -2) * signal
    votes = {bit: Fraction(v, len(rows)) for bit, v in sums.items()}
    if prior is not None and free:
        # Integrate the signed vote of h. A positive leaf contributes only
        # if it meets this face and fixes the direction of the vote.
        counts.intersections += len(prior)
        for fixed, assignment in prior:
            if (assignment ^ value) & fixed & pins:
                continue
            weight = Fraction(2, 1 << (fixed | pins).bit_count())
            for bit in free:
                if bit & fixed:
                    counts.prior_terms += 1
                    votes[bit] += weight if bit & assignment else -weight
        votes = {bit: abs(v) for bit, v in votes.items()}
    return (min(ones, total - ones), int(2 * ones > total)), votes


def _stage(plan: Bounds, rho: Fraction, rows: list[Row], prior: list[Face] | None) -> Stage:
    counts = Counts(len(rows), len(rows) * (plan.n + 1) if prior is None else 0)
    admitted: dict[Face, list[int]] = {}
    constants = {}
    bits = [1 << i for i in range(plan.n)]
    level = {ROOT}
    d = 0
    while level:
        threshold = 3 * plan.tau / (4 << d)
        by_bit: dict[int, list[tuple[Fraction, Face]]] = {}
        for face in sorted(level):
            free = [b for b in bits if not face[0] & b] if d < plan.D else []
            constants[face], votes = _statistics(rows, prior, face, free, counts)
            if face == ROOT:
                root_votes = votes
            admitted[face] = []
            local = []
            for bit, p in votes.items():
                if p < threshold:
                    counts.weak += 1
                elif d < plan.a:
                    by_bit.setdefault(bit, []).append((-p, face))
                else:
                    local.append((-p, bit))
            if local:
                admitted[face] = [b for _, b in sorted(local)[:plan.M]]
                counts.late_dropped += len(local) - len(admitted[face])
        # Early comparisons need the complete level, including tied faces.
        for bit, candidates in by_bit.items():
            for _, face in sorted(candidates)[:plan.K]:
                admitted[face].append(bit)
            counts.early_dropped += max(0, len(candidates) - plan.K)
        children = set()
        for face in level:
            admitted[face].sort()
            counts.splits += len(admitted[face])
            for bit in admitted[face]:
                children.update(_children(face, bit))
        level = children
        d += 1
    counts.states = len(admitted)
    tree, leaves, mistakes = _fit(plan.s, constants, admitted, counts)
    return Stage(rho, tree, leaves, mistakes, counts, root_votes, admitted)


def _fit(s: int, constants: dict[Face, tuple[int, int]], admitted: dict[Face, list[int]],
         counts: Counts) -> tuple[Tree, int, int]:
    """Optimize joint mistake counts at every attainable exact leaf count."""
    table: Table = {}
    for face in reversed(admitted):
        best: dict[int, tuple[int, Choice]] = {1: constants[face]}
        for bit in admitted[face]:
            low, high = _children(face, bit)
            for a, (left, _) in table[low].items():
                for b, (right, _) in table[high].items():
                    counts.dp_trials += 1
                    k = a + b
                    candidate = (left + right, (bit, a))
                    if k <= s and (k not in best or candidate < best[k]):
                        best[k] = candidate
        table[face] = best
        counts.dp_entries += len(best)
    root = table[ROOT]
    size = min(root, key=lambda k: (root[k][0], k))
    tree = _emit(table, size)
    counts.written = 2 * size - 1
    return tree, size, root[size][0]


def _emit(table: Table, size: int) -> Tree:
    """Expand every occurrence into a fresh tuple without recursive calls."""
    todo: list[int | tuple[Face, int]] = [(ROOT, size)]
    built: list[Tree] = []
    while todo:
        item = todo.pop()
        if isinstance(item, int):
            high, low = built.pop(), built.pop()
            built.append((item, low, high))
            continue
        face, k = item
        choice = table[face][k][1]
        if isinstance(choice, int):
            built.append(choice)
        else:
            bit, a = choice
            low, high = _children(face, bit)
            todo.extend((bit, (high, k - a), (low, a)))
    return built[0]
