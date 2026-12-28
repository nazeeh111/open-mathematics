"""A layered binary program, with one transition at every position."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Program:
    # layers[i][b][q] gives the next state, starting from 0.
    layers: tuple
    outputs: tuple

    def __call__(self, word):
        assert len(word) == len(self.layers)
        q = 0
        for layer, bit in zip(self.layers, word):
            q = layer[bit][q]
        return self.outputs[q]

    @property
    def width(self):
        return max([len(self.outputs)] + [len(layer[0]) for layer in self.layers])

    def transitions(self):
        """Pad unused states to a common state space of size width."""
        w = self.width
        return tuple(tuple(row + (0,) * (w - len(row)) for row in layer)
                     for layer in self.layers)

    def extremes(self, sign):
        """In an increasing program, enumerate maximal zeros or minimal ones.

        An augmented state stores the main state and the set of states
        reached by reversing exactly one earlier occurrence of sign.
        """
        if sign not in (0, 1):
            raise ValueError("Sign must be zero or one")
        start = (0, frozenset())
        current = {start}
        transitions = []
        for layer in self.layers:
            table = {}
            nxt = set()
            for q, flips in current:
                steps = []
                for bit in (0, 1):
                    changed = {layer[bit][p] for p in flips}
                    if bit == sign:
                        changed.add(layer[1 - bit][q])
                    state = layer[bit][q], frozenset(changed)
                    nxt.add(state)
                    steps.append(state)
                table[q, flips] = steps
            transitions.append(table)
            current = nxt

        viable = [{(q, flips) for q, flips in current
                   if self.outputs[q] == sign and
                   all(self.outputs[p] != sign for p in flips)}]
        for table in reversed(transitions):
            viable.append({state for state, pair in table.items()
                           if any(v in viable[-1] for v in pair)})
        viable.reverse()
        todo = [((), start)]
        while todo:
            prefix, state = todo.pop()
            j = len(prefix)
            if state not in viable[j]:
                continue
            if j == len(transitions):
                yield prefix
            else:
                for bit in (1, 0):
                    todo.append((prefix + (bit,), transitions[j][state][bit]))
