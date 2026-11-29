"""Finite descent search for a binary image of the fixed point b5."""

import argparse
from collections import deque
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path

SOURCE = ("01", "23", "4", "21", "0")
CODINGS = (
    ("0000", "1011", "0011", "1101", "10"),
    ("0000", "1101", "1100", "01", "1011"),
)
FORMULA = ("ABCDADC", "CDADCBA")
VARIABLES = "ABCD"
FREEZE_SPLITS = {
    var: str.maketrans({other: " " for other in VARIABLES if other != var})
    for var in VARIABLES
}


def apply(word, morphism):
    return "".join(morphism[int(letter)] for letter in word)


def subwords(word, size):
    return {word[i : i + size] for i in range(len(word) + 1 - size)}


@cache
def source_factors(size):
    """Every size-letter output factor is covered by at most size input letters."""
    prefix = "0"
    while len(prefix) < size:
        prefix = apply(prefix, SOURCE)
    seen = subwords(prefix, size)
    pending = list(seen)
    while pending:
        word = pending.pop()
        for factor in subwords(apply(word, SOURCE), size) - seen:
            seen.add(factor)
            pending.append(factor)
    return seen


class Step:
    def __init__(self, morphism, window, left_margin, right_margin, threshold):
        self.morphism = morphism
        self.window = window
        self.left_margin = left_margin
        self.right_margin = right_margin
        self.threshold = threshold
        self.binary = morphism != SOURCE
        self.factor_cache = {}
        self.decode_cache = {}
        self.left_cache = {}
        self.right_cache = {}
        self.freeze_masks = {}
        self.cut_masks = {}
        self.prefix_masks = {}
        self.suffix_masks = {}
        self.context_masks = {}
        self.seams = {}
        self.left_padding = {part[:cut] for part in morphism for cut in range(len(part))}
        self.right_padding = {part[cut:] for part in morphism for cut in range(1, len(part) + 1)}
        starts, ends = self.cut_types()
        self.types = list(product(sorted(starts), sorted(ends)))
        self.short = sorted(
            {word[:length] for word in self.factors(threshold) for length in range(1, threshold)}
        )
        self.projection_length = min(6, threshold)
        projections = sorted(self.factors(self.projection_length))
        self.projection_ids = {word: 1 << i for i, word in enumerate(projections)}
        self.context_short = [word for word in self.short if len(word) < self.projection_length]

    def factors(self, length):
        if not self.binary:
            return source_factors(length)
        if length not in self.factor_cache:
            self.factor_cache[length] = {
                factor
                for source in source_factors(length)
                for factor in subwords(apply(source, self.morphism), length)
            }
        return self.factor_cache[length]

    def has_factor(self, word):
        return not word or word in self.factors(len(word))

    def cut_types(self):
        if len(set(self.morphism)) != len(self.morphism):
            raise ValueError("Each source letter must have a distinct codeword")
        profiles = {}
        for source in source_factors(self.window + 1):
            image = apply(source, self.morphism)
            boundaries = {0}
            position = 0
            for c in source:
                position += len(self.morphism[int(c)])
                boundaries.add(position)
            for i in range(len(image) + 1 - self.window):
                word = image[i : i + self.window]
                profile = tuple(
                    cut
                    for cut in range(self.left_margin, self.window + 1 - self.right_margin)
                    if i + cut in boundaries
                )
                if profiles.setdefault(word, profile) != profile:
                    raise ValueError(f"Conflicting cut profile for {word}")
                if not profile:
                    raise ValueError(f"No cut for {word}")
        if profiles.keys() != self.factors(self.window):
            raise ValueError("Incomplete window factor table")
        starts = {word[: cuts[0]] for word, cuts in profiles.items()}
        ends = {word[cuts[-1] :] for word, cuts in profiles.items()}
        self.window_ids = {word: i for i, word in enumerate(sorted(profiles))}
        self.window_starts = {}
        self.window_ends = {}
        for word, i in self.window_ids.items():
            profile = profiles[word]
            start = word[:profile[0]]
            end = word[profile[-1]:]
            self.window_starts[start] = self.window_starts.get(start, 0) | (1 << i)
            self.window_ends[end] = self.window_ends.get(end, 0) | (1 << i)
        if max(map(len, starts)) + max(map(len, ends)) >= self.threshold:
            raise ValueError("The selected trims may leave an empty interior")
        if self.window > self.threshold:
            raise ValueError("Every long variable image must contain a full window")
        # A cut is omitted at one outer edge, so every image strictly shrinks.
        if self.left_margin + self.right_margin <= 0:
            raise ValueError("Desubstitution must discard at least one symbol")
        return starts, ends

    def decode(self, word):
        if word not in self.decode_cache:
            if not word:
                self.decode_cache[word] = ("",)
            elif not self.has_factor(word):
                self.decode_cache[word] = ()
            else:
                self.decode_cache[word] = tuple(
                    letter + tail
                    for letter, code in zip("01234", self.morphism)
                    if word.startswith(code)
                    for tail in self.decode(word[len(code) :])
                    if letter + tail in source_factors(1 + len(tail))
                )
        return self.decode_cache[word]

    def left(self, word):
        if not word:
            return ("",)
        if word not in self.left_cache:
            self.left_cache[word] = tuple(
                sorted({result for pad in self.left_padding for result in self.decode(pad + word)})
            )
        return self.left_cache[word]

    def right(self, word):
        if not word:
            return ("",)
        if word not in self.right_cache:
            self.right_cache[word] = tuple(
                sorted({result for pad in self.right_padding for result in self.decode(word + pad)})
            )
        return self.right_cache[word]

    def freeze(self, fragments, var):
        # Only runs containing the chosen variable can change. The input
        # state's other literal runs have already passed the factor test.
        runs = {
            run
            for frag in fragments
            for run in frag.translate(FREEZE_SPLITS[var]).split()
            if var in run
        }
        allowed = (1 << len(self.short)) - 1
        for run in runs:
            if run not in self.freeze_masks:
                self.freeze_masks[run] = sum(
                    1 << i for i, value in enumerate(self.short)
                    if self.has_factor(run.replace(var, value))
                )
            allowed &= self.freeze_masks[run]
            if not allowed:
                return
        while allowed:
            low_bit = allowed & -allowed
            value = self.short[low_bit.bit_length() - 1]
            yield tuple(frag.replace(var, value) for frag in fragments)
            allowed ^= low_bit

    def cut_options(self, kind, literal, start, end):
        if kind == "loop":
            return self.decode(end + literal + start)
        if kind == "inner-start":
            return self.decode(literal + start)
        if kind == "inner-end":
            return self.decode(end + literal)
        if kind == "start":
            return self.left(literal + start)
        return self.right(end + literal)

    def allowed_cuts(self, kind, literal):
        key = (kind, literal)
        if key not in self.cut_masks:
            self.cut_masks[key] = sum(
                1 << i for i, (start, end) in enumerate(self.types)
                if self.cut_options(kind, literal, start, end)
            )
        return self.cut_masks[key]

    def projected_prefixes(self, left):
        if not left:
            return -1
        if left not in self.prefix_masks:
            self.prefix_masks[left] = sum(
                self.projection_ids[word[len(left):]]
                for word in self.factors(len(left) + self.projection_length)
                if word.startswith(left)
            )
        return self.prefix_masks[left]

    def projected_suffixes(self, right):
        if not right:
            return -1
        if right not in self.suffix_masks:
            self.suffix_masks[right] = sum(
                self.projection_ids[word[:self.projection_length]]
                for word in self.factors(len(right) + self.projection_length)
                if word.endswith(right)
            )
        return self.suffix_masks[right]

    def short_context(self, left, right):
        if not left and not right:
            return -1
        key = (left, right)
        if key not in self.context_masks:
            self.context_masks[key] = sum(
                1 << i for i, word in enumerate(self.context_short)
                if self.has_factor(left + word + right)
            )
        return self.context_masks[key]

    def possible_contexts(self, fragments):
        contexts = {label: set() for label in VARIABLES}
        for frag in fragments:
            for i, label in enumerate(frag):
                if label not in contexts:
                    continue
                left = i
                right = i + 1
                while left > 0 and frag[left - 1].isdigit():
                    left -= 1
                while right < len(frag) and frag[right].isdigit():
                    right += 1
                contexts[label].add((frag[left:i], frag[i + 1:right]))
        for surrounds in contexts.values():
            prefixes = suffixes = -1
            for left, right in surrounds:
                prefixes &= self.projected_prefixes(left)
                suffixes &= self.projected_suffixes(right)
            if prefixes and suffixes:
                continue
            short = -1
            for left, right in surrounds:
                short &= self.short_context(left, right)
            if not short:
                return False
        return True

    def seam_choices(self, literal):
        if literal not in self.seams:
            size = len(self.window_ids)
            left_masks = [0] * size
            right_masks = [0] * size
            right_offset = self.window + len(literal)
            for word in self.factors(right_offset + self.window):
                if word[self.window:right_offset] == literal:
                    left_id = self.window_ids[word[:self.window]]
                    right_id = self.window_ids[word[right_offset:]]
                    left_masks[right_id] |= 1 << left_id
                    right_masks[left_id] |= 1 << right_id
            self.seams[literal] = (left_masks, right_masks)
        return self.seams[literal]

    @staticmethod
    def union_masks(masks, domain):
        possible = 0
        while domain:
            low_bit = domain & -domain
            possible |= masks[low_bit.bit_length()-1]
            domain ^= low_bit
        return possible

    def restrict_windows(self, domains, seams):
        changed = True
        while changed:
            changed = False
            for left, literal, right in seams:
                left_id = (left, "end")
                right_id = (right, "start")
                left_masks, right_masks = self.seam_choices(literal)
                allowed_left = domains[left_id] & self.union_masks(left_masks, domains[right_id])
                allowed_right = domains[right_id] & self.union_masks(right_masks, allowed_left)
                if not allowed_left or not allowed_right:
                    return False
                if (allowed_left, allowed_right) != (domains[left_id], domains[right_id]):
                    changed = True
                    domains[left_id], domains[right_id] = allowed_left, allowed_right
        return True

    def descend(self, fragments, variables, prune=False):
        # Each edge is an existing literal region with zero, one or two live
        # variables adjacent. All of them must admit a boundary-consistent
        # decoding for the chosen left/right trims of the bordering variables.
        all_edges = []
        for frag in fragments:
            prev = ""
            const = ""
            edges = []
            for ch in frag:
                if ch.isalpha():
                    edges.append((prev, const, ch))
                    prev = ch
                    const = ""
                else:
                    const += ch
            edges.append((prev, const, ""))
            all_edges.append(edges)
        flat = set(edge for edges in all_edges for edge in edges)
        seams = sorted(edge for edge in flat if edge[0] and edge[2])
        window_domain = (1 << len(self.window_ids)) - 1
        domains = {(var, role): window_domain for var in variables for role in ("start", "end")}
        if prune:
            for left, literal, right in sorted(flat):
                if not left and literal:
                    domains[(right, "start")] &= sum(
                        1 << self.window_ids[word[len(literal):]]
                        for word in self.factors(len(literal) + self.window)
                        if word.startswith(literal)
                    )
                if not right and literal:
                    domains[(left, "end")] &= sum(
                        1 << self.window_ids[word[:self.window]]
                        for word in self.factors(len(literal) + self.window)
                        if word.endswith(literal)
                    )
            if not all(domains.values()) or not self.restrict_windows(domains, seams):
                return
        order = sorted(
            variables, key=lambda ch: (-sum(ch in (l, r) for l, _, r in flat), ch)
        )
        staged = {var: [] for var in order}
        order_index = {var: i for i, var in enumerate(order)}
        for edge in sorted(flat):
            left, _, right = edge
            var = max(filter(bool, (left, right)), key=order_index.__getitem__)
            staged[var].append(edge)
        assignment = {}
        choices = {}

        def visit(i, domains):
            if i == len(order):
                per_fragment = [
                    tuple(
                        "".join(value + edge[2] for value, edge in zip(values, edges))
                        for values in product(*(choices[edge] for edge in edges))
                    )
                    for edges in all_edges
                ]
                yield from product(*per_fragment)
                return
            var = order[i]
            allowed = (1 << len(self.types)) - 1
            constraints = []
            for edge in staged[var]:
                left, literal, right = edge
                if left == var and right == var:
                    kind = "loop"
                elif right == var:
                    kind = "inner-start" if left else "start"
                    if left:
                        literal = assignment[left][1] + literal
                else:
                    kind = "inner-end" if right else "end"
                    if right:
                        literal += assignment[right][0]
                allowed &= self.allowed_cuts(kind, literal)
                if not allowed:
                    return
                constraints.append((edge, kind, literal))
            while allowed:
                low_bit = allowed & -allowed
                start, end = self.types[low_bit.bit_length() - 1]
                child_domains = domains
                if prune:
                    start_id, end_id = (var, "start"), (var, "end")
                    start_domain = domains[start_id] & self.window_starts[start]
                    end_domain = domains[end_id] & self.window_ends[end]
                    if not start_domain or not end_domain:
                        allowed ^= low_bit
                        continue
                    child_domains = dict(domains)
                    child_domains[start_id], child_domains[end_id] = start_domain, end_domain
                    if not self.restrict_windows(child_domains, seams):
                        allowed ^= low_bit
                        continue
                assignment[var] = (start, end)
                for edge, kind, literal in constraints:
                    choices[edge] = self.cut_options(kind, literal, start, end)
                yield from visit(i + 1, child_domains)
                allowed ^= low_bit

        yield from visit(0, domains)


def search(coding, limit, certificate=None, prune=False, arc_prune=False):
    use = (
        (Step(coding, 10, 0, 1, 10) if coding == CODINGS[0] else Step(coding, 10, 1, 0, 10)),
        Step(SOURCE, 3, 0, 1, 4),
    )
    seen = set()
    queue = deque()
    transitions = [0, 0]

    def add(level, state):
        # Literal runs are checked by freeze or decode before insertion.
        # A fully literal fragment has thus been met and can be forgotten.
        normalized = tuple(sorted({frag for frag in state if not frag.isdigit()}))
        key = (level, normalized)
        if key not in seen and (
            not (prune or arc_prune) or use[level].possible_contexts(normalized)
        ):
            seen.add(key)
            queue.append(key)

    add(0, FORMULA)
    rounds = 0
    while queue and rounds < limit:
        rounds += 1
        level, state = queue.popleft()
        if not state:
            print(f"SATISFIED TERMINAL after {rounds} states", flush=True)
            return 1
        step = use[level]
        variables = sorted(set(ch for frag in state for ch in frag if ch.isalpha()))
        for var in variables:
            transitions[0] += len(step.short)
            for replacement in step.freeze(state, var):
                add(level, replacement)
        for replacement in step.descend(state, variables, arc_prune):
            transitions[1] += 1
            add(1, replacement)
        if rounds == 1 or rounds % 10000 == 0:
            print(f"processed {rounds}, discovered {len(seen)}, frontier {len(queue)}, transitions {transitions}", flush=True)
    if queue:
        print(f"INCOMPLETE limit {limit}, discovered {len(seen)}, frontier {len(queue)}", flush=True)
        return 2
    fingerprint = sha256()
    ordered = sorted(seen)
    for level, state in ordered:
        fingerprint.update(f"{level} {' '.join(state)}\n".encode())
    if certificate is not None:
        with certificate.open("w", encoding="ascii", newline="\n") as output:
            for level, state in ordered:
                output.write(f"{level} {' '.join(state)}\n")
    print(f"CLOSED {len(seen)} states, {transitions} transitions", flush=True)
    print(f"SHA256 {fingerprint.hexdigest()}", flush=True)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("candidate", type=int, choices=(1, 2))
    parser.add_argument("--limit", type=int, default=1000000)
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--prune", action="store_true")
    parser.add_argument("--arc-prune", action="store_true")
    args = parser.parse_args()
    raise SystemExit(search(CODINGS[args.candidate - 1], args.limit, args.certificate, args.prune, args.arc_prune))
