# Home quadrants at an endpoint of the cut history

Suppose a cut has two complementary pairs of units A and B. On one side the entire outward cost is twelve, with two-unit coefficients six on A and three on B. On the opposite side B also has coefficient three. The [four-man enumeration](canonical-three.md) shows why each B history consists of two disjoint swaps. A three-event chain would consume seven cross edges, leaving insufficient room for the opposite coefficient three, which requires at least four. The six on A consumes eight edges. Its eight changes and the four B changes account for the entire cost-twelve side.

Orient that side first. All partners are initially within their respective four-person groups. Run the twelve changes, the middle cut and then the two B-local swaps on the upper side. The B-only events can be placed first there because their causal support contains no other units. Each A man has now met all four A women, and each B man has met all four B women. All participants remained home up to this point. By no return, anyone who leaves afterward remains away. In an excess candidate everyone must leave: an individual remaining home would miss at least four stable pairs, violating the previously proved requirement of at least 63. Thus the [quadrant theorem](quadrant-cut.md) bounds these cases by 268. The reversed orientation is identical.

Replay from the problem directory after building the [exact-side prerequisites](six-side-exact.md).

```sh
python3 six-side-exact-join.py six-side-exact-ranked.txt --quadrant
```

The [completed replay](six-side-quadrant.txt) bounds ranks five through eight by 272, 275, 279 and 279 respectively. Together with the lower and higher rank results this yields 268 ≤ M(8) ≤ 279. With at most 63 stable pairs the unrestricted ceiling is 270.
