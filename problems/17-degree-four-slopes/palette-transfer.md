# High algebraic degrees in a prescribed-direction quartic drawing

For m a power of two, there is a simple graph on 6(m+1) vertices of maximum degree four with its edges labeled by the five pentagon directions P={∞,0,−1,−φ,−1/φ} and a variable direction t. For positive finite t these labels admit a proper drawing **exactly when tᵐ=φ**, where φ=(1+√5)/2. The positive solution has degree m over Q(φ). Thus algebraic degrees required for labeled instances grow linearly in the graph order. When m is even, the *ordinary graphs* all admit one fixed rational five-slope palette, as shown below.

## A module multiplying a signed horizontal width

Use four vertices A,B,C,D with edges AB,BC,AC,BD,CD. Prescribe horizontal AB and CD, vertical BC, and slope −1 on BD. In a variable module prescribe slope t on AC. If A is the origin and B=(w,0), the equations give C=(w,tw), D=(w−tw,tw). The outgoing horizontal bar D→C therefore has signed width tw. A comparator module instead uses slope −1/φ on AC and takes its outgoing bar in the order C→D. Its signed width is w/φ. Every input bar is ordered A→B.

Arrange m variable modules followed by one comparator in a cycle. For each link insert two new vertices forming a horizontal intermediate bar. Connect corresponding ordered endpoints of the old output bar and intermediate bar by two edges of slope g=−φ. Connect the intermediate bar to the next input bar in the same way, using h=−1/φ on entry to a variable module and h=t on entry to the comparator. Parallel edges between corresponding endpoints of two horizontal bars enforce equal signed widths whenever their slope is nonhorizontal: both endpoint displacements have the same vertical component and hence the same horizontal component. Here the parallel edges have different endpoints, so the graph is simple.

Each module vertex has internal degree two or three and exactly one external link edge. Each intermediate vertex has degree three. Closure returns the initial nonzero signed width w to wtᵐ/φ, proving necessity.

## Proper drawings at the positive root

Choose t=φ^(1/m), so 1<t≤φ. Start with width 1 and use the widths forced by the modules around the cycle. Each local module is proper. Its four points lie two each on two different horizontal lines. At every variable module no segment between two local points has slope g or h: besides the prescribed directions, the missing chord AD has slope t/(1−t)≤−φ². At the comparator the input direction t is positive, and none of its local chords has direction g; the missing chord has slope −1/(φ+1). Both connector directions at each intermediate bar are nonhorizontal.

Choose a generic point for each module center. At the scale of the centers, route each link through the intersection of the line of slope g from its tail center with the line of slope h from its head center. The two slopes differ. The centers and bends can be taken distinct, with no third point on any segment. Indeed, choose centers avoiding collinearity along any of these finitely many directions. A bend cannot lie on the other incident line at either endpoint, since the two incident directions there are different. A line based at any other center can be kept away from the bend by varying that center. These finite exclusions also keep bends distinct, including the two oppositely directed links when m=1.

Put a copy of every local module at its center, scaled by a common small ε>0 after incorporating its prescribed width. For each connecting pair of bars, intersect the two connector lines through their left ordered endpoints to obtain the first intermediate vertex. The intersection for the second ordered endpoints is its translate by the common signed horizontal width. This gives the intermediate bar exactly, and its vertices approach the chosen bend as ε tends to zero. Distinct center and bend neighborhoods are disjoint for small ε. Every third neighborhood clears every nonincident connector by the center drawing's positive clearances. A vertex in an endpoint neighborhood cannot block a connector because its offset from the endpoint is a local chord nonparallel to that connector. This proves sufficiency with all edges straight.

In Q(√5), φ is not a square since its algebraic conjugate is negative. Put a₀=φ and aⱼ₊₁=√aⱼ>0. If adjoining aⱼ₊₁ gives a quadratic extension, its norm to the previous real field is −aⱼ<0. Thus aⱼ₊₁ cannot be a square in the new field either: the norm of a square would be a square in the previous field. Induction gives [Q(φ)(φ^(1/m)):Q(φ)]=m for m=2ᵏ.

## Redrawing the same graphs with rational directions

For even m, use the same local shape in every module: A=(0,0), B=(1,0), C=(1,1), D=(2,1). Scale each shape by its incoming signed width. A variable module reverses this width with its D→C output, and the comparator preserves it with its C→D output. After an even number of reversals the widths close. Use slopes 2 and 3 on the two legs of each link. Neither is a local chord direction, so the preceding center and clearance argument applies. Every edge now has one of the slopes {∞,0,1,2,3}. This is why an isolated high-degree parameter in a labeled search need not be a boundary for the unrestricted slope number.

[Linear algebra and finite slope tests](palette-limits.md) · [Exact drawing replay](palette/transfer_ring.py) · [Lean transfer equations](lean/PaletteTransfer.lean)
