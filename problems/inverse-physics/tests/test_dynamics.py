import unittest
from math import inf

from inverse_physics.dynamics import Dynamics, tracer


class TestDynamics(unittest.TestCase):
    def test_transport(self):
        d = tracer()
        self.assertEqual(d.plan().cost, 3)
        self.assertEqual(d.plan(fixed=True).cost, inf)
        for path, _ in d.initial:
            s = d.initial
            for bit in path:
                test = d.plan(s).tests[0]
                s = d.observe(s, test, bit)
            self.assertEqual(d.accepted(s), [path])

    def test_delayed_effect_cycles(self):
        keys = ["a", "b"]
        edges = []
        for w in keys:
            edges.extend(
                [
                    (w, "start", "wait", "-", "start"),
                    (w, "start", "heat", "-", "warm"),
                    (w, "warm", "tap", w, "done"),
                    (w, "warm", "wait", "-", "warm"),
                ]
            )
        d = Dynamics(
            dict.fromkeys(keys, "start"),
            {x: x for x in keys},
            {"heat": 2, "wait": 1, "tap": 3},
            edges,
        )
        self.assertEqual(d.plan().cost, 5)
        self.assertEqual(d.plan(fixed=True).tests, ("heat", "tap"))
        self.assertRaises(ValueError, d.observe, d.initial, "heat", "incompatible")

    def test_nonobservable_adversarial_branch(self):
        edges = [
            ("a", "a0", "look", "left", "a0"),
            ("a", "a0", "look", "same", "a0"),
            ("b", "b0", "look", "right", "b0"),
            ("b", "b0", "look", "same", "b0"),
        ]
        d = Dynamics({"a": "a0", "b": "b0"}, {"a": "a", "b": "b"}, {"look": 1}, edges)
        self.assertEqual(d.plan().cost, inf)
        self.assertEqual(d.plan(fixed=True).cost, inf)
        self.assertEqual(d.accepted(d.observe(d.initial, "look", "right")), ["b"])

    def test_nonmonotone_eligibility(self):
        # An answer in one branch can be obtained early, but if every fixed
        # action is required to be legal there, it cannot be discarded.
        states = {"a": "start", "b": "start", "c": "start"}
        edges = [(x, "start", "tap", "singleton" if x == "a" else "joint", "warm") for x in states]
        edges.extend((w, "warm", "read", w, "done") for w in "bc")
        d = Dynamics(states, {w: w for w in states}, {"tap": 1, "read": 1}, edges)
        self.assertEqual(d.plan().cost, 2)
        self.assertEqual(d.plan(fixed=True).cost, inf)
