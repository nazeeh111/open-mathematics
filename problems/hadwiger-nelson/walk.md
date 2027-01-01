# A forced walk of 188 unit steps

The [row-restricted wave model](wave.md) admits a finite obstruction even for choices made separately at every point. This proof uses neither measure nor angle integration. The [Lean theorem](lean/Slots.lean) is about functions of two real variables. The bounding box, label formula and unit-distance conclusion are all included.

**Theorem.** In the rectangle $[-5/2,5/2]\times[0,2]$ every labelling obeying the row lists below has a monochromatic unit segment. The lists can be restricted to a particular sequence of 189 points.

Use parameters
$$
 0.9\le w\le1,\qquad 0\le h\le .4331,\qquad w-h\ge .484 .
$$
These include all parameters in the wave bound. Column $j\in\mathbb Z$ has vertical origin
$$
 o_j=\tfrac34\lfloor j/2\rfloor-\tfrac14(j\bmod 2).
$$
At a point $(u,v)$ one may choose the label $(k\bmod3)+3(j\bmod2)$ whenever
$$
 jw-h\le u\le (j+1)w+h,\qquad
 o_j+k/2\le v\le o_j+(k+1)/2 .
$$
These are the same slots numbered in left-to-right order. Endpoints are included.

## Two paths

Take $\epsilon=1/2000$. The three horizontal lengths used are
$$
 a=\sqrt{1-(.5-2\epsilon)^2},\quad
 b=\sqrt{1-.25^2},\quad
 c=\sqrt{1-(.375+\epsilon)^2}.
$$
The displacement to the left after four steps will be $D=2c-a-b$. Squaring rational endpoints gives $.86660<a<.86661$, $.96824<b<.96825$, $.92682<c<.92683$, hence $.0187<D<.019$.

Start at $u=.434$ on the bottom line. Follow the left column of points upwards, then the right column downwards, restarting $u$ each time at the new horizontal coordinate.

| Step | Upwards | Downwards | Required label along a proper walk |
|---|---|---|---|
| 0 | $(u,\epsilon)$ | $(u,1.5+\epsilon)$ | 0 |
| 1 | $(u+a,.5-\epsilon)$ | $(u-c,1.125)$ | 4 |
| 2 | $(u+a+b,.75-\epsilon)$ | $(u-2c,.75-\epsilon)$ | 2 |
| 3 | $(u+a+b-c,1.125)$ | $(u-2c+a,.25+\epsilon)$ | 5 |
| 4 | $(u-D,1.5+\epsilon)$ | $(u-D,\epsilon)$ | 0 |

Every segment has length exactly one. Each traversal starts with $u\ge-h$ if it can start in colour 0, since the only such slot there is column 0. The upper bounds are $u\le .434$ going up and $u\le .416$ going down.

To check the forcing, a point of horizontal coordinate $v$ between $jw+h$ and $(j+2)w-h$ strictly can use only columns $j,j+1$. At the indicated heights each such pair permits at most the two labels in the following table, in column order. The list may have already lost a label if its slot does not reach the point.

| Step | Left column index going up | Left column index going down | Possible labels |
|---|---|---|---|
| 0 | −1 | −1 | 5, 0 |
| 1 | 0 | −2 | 0, 4 |
| 2 | 1 | −3 | 4, 2 |
| 3 | 0 | −2 | 2, 5 |
| 4 | −1 | −1 | 5, 0 |

For the first point $u=.434>h$, excluding 5. At every step a proper walk must take the second of the two labels, since the first repeats the preceding label. For the horizontal inequalities there are three places where it helps to use the preceding choice. Going up, step 1 in colour 4 gives $u+a\ge w-h$, so $u+a+b>w+h$. Step 2 in colour 2 gives $u+a+b\ge2w-h$, so $u+a+b-c>h$ since $2(w-h)>c$. Going down, step 2 in colour 2 gives $u-2c\ge-2w-h$, so $u-2c+a>-2w+h$. All other strict inequalities follow by substitution of the displayed bounds. In particular even the third point of the downward walk has $u-2c<-(w+h)$ from $.416-2(.92682)<-1.4331$. The final first coordinate is still greater than $-w+h$ since $w-2h>.019$.

Thus 23 repetitions of the two paths, followed by one upward traversal, force colour 0 at a point whose horizontal coordinate is $.434-47D<-.4331$. This is impossible. All points are inside the stated rectangle.

## Two checks

* [Slots.lean](lean/Slots.lean) proves the assertion about a whole rectangle. It uses a linear arithmetic argument for the lists and checks the squared distances in the real field. [Acceptance.lean](lean/Acceptance.lean) prints the theorem's dependencies.
* [walk.py](checks/walk.py) checks just the prescribed finite sequence. It forms a superset of the slot lists for each of 200 bins of widths by bounding the three square roots with integers. It keeps all labels reachable by a proper labelling of the path prefix and verifies that this set becomes empty in every bin. [Output](checks/walk.json).

The graph consisting of these path edges without position-dependent lists is bipartite. An unrestricted colouring is allowed to use additional labels at the very points where the argument forces a change.
