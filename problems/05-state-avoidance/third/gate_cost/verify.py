from collections import deque
from pathlib import Path


def image(states, letter):
    return frozenset(letter[x] for x in states)


def replay(gate):
    q = len(gate) - 1
    clock = tuple((x + 1) % q for x in range(q)) + (q,)
    states = frozenset(range(q + 1))
    letters = (clock, gate)

    for start in states:
        reached = {start}
        queue = [start]
        for state in queue:
            for letter in letters:
                neighbor = letter[state]
                if neighbor not in reached:
                    reached.add(neighbor)
                    queue.append(neighbor)
        assert reached == states

    queue = deque([states])
    steps = {states: ""}
    shortest_avoid = None
    shortest_reset = None
    while queue:
        current = queue.popleft()
        word = steps[current]
        if shortest_avoid is None and q not in current:
            shortest_avoid = word
        if shortest_reset is None and len(current) == 1:
            shortest_reset = word
        if shortest_avoid is not None and shortest_reset is not None:
            break
        for name, letter in zip("ba", letters, strict=True):
            successor = image(current, letter)
            if successor not in steps:
                steps[successor] = word + name
                queue.append(successor)

    frontier = {states: ""}
    first = None
    sizes = []
    for depth in range(6):
        sizes.append(len(frontier))
        avoided = [(word, current) for current, word in frontier.items() if q not in current]
        if avoided:
            first = min(avoided)
            assert depth == 5
            break
        next_frontier = {}
        for current, word in frontier.items():
            for time in range(q):
                successor = image(current, gate)
                candidate = word + "b" * time + "a"
                if successor not in next_frontier or candidate < next_frontier[successor]:
                    next_frontier[successor] = candidate
                current = image(current, clock)
        frontier = next_frontier
    assert first is not None and shortest_reset is not None and shortest_avoid is not None
    word, expected_image = first
    actual_image = states
    for name in word:
        actual_image = image(actual_image, letters["ba".index(name)])
    assert actual_image == expected_image and word.count("a") == 5
    print(
        f"n={q+1} gate-cost=5 layers={','.join(map(str, sizes))} "
        f"shortest={len(shortest_avoid)} reset={len(shortest_reset)} gate-witness={word}"
    )


def main():
    path = Path(__file__).resolve().with_name("examples.txt")
    for line in path.read_text().splitlines():
        n, *gate = map(int, line.split())
        assert n == len(gate)
        replay(gate)


if __name__ == "__main__":
    main()
