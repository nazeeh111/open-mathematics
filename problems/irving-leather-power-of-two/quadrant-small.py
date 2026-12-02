"""Check the four-person deletion counts needed for the balanced-cut bound."""
import importlib.util
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

spec = importlib.util.spec_from_file_location("four", Path(__file__).with_name("size-four.py"))
four = importlib.util.module_from_spec(spec)
spec.loader.exec_module(four)


def partial_count(short, long, active):
    """Only short-side agents in active participate; all long-side agents remain."""
    count = 0
    for chosen in permutations(range(len(long)), len(active)):
        assignment = dict(zip(active, chosen))
        inverse = dict(zip(chosen, active))
        if all(j in inverse and long[j].index(inverse[j]) < long[j].index(i)
               for i in active for j in short[i][:short[i].index(assignment[i])]):
            count += 1
    return count


def three_maximum():
    # Relabel the long side so the first short-side list is the identity.
    orders = tuple(permutations(range(3)))
    return max(partial_count((orders[0],) + lists[:2], lists[2:], (0, 1, 2))
               for lists in product(orders, repeat=5))


def audit():
    orders = four.MATCHINGS
    triples = tuple(combinations(four.PEOPLE, 3))
    successors = {p: [(q, s) for q in orders if (s := four.one_cycle(p, q))]
                  for p in orders}
    histogram = Counter()
    near = Counter()

    def visit(history, seen, supports):
        number = four.ideals(supports)
        histogram[number] += 1
        if number >= 9:
            men, women = four.normalized_rankings(history)
            for short, long in ((men, women), (women, men)):
                triples_counts = tuple(partial_count(short, long, t) for t in triples)
                near[number, len(seen), triples_counts] += 1
        for following, support in successors[history[-1]]:
            additions = {(i, following[i]) for i in support}
            if seen.isdisjoint(additions):
                visit(history + (following,), seen | additions, supports + (support,))
    initial = tuple(four.PEOPLE)
    visit((initial,), set(enumerate(initial)), ())
    print("order-three maximum:", three_maximum())
    print("four-person histories:", sum(histogram.values()))
    print("at least nine, both orientations (count, visited pairs, four deletion counts):")
    for signature, frequency in sorted(near.items()):
        print(signature, frequency)


if __name__ == "__main__":
    audit()
