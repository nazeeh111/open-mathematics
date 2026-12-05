# Restoring one omitted facet in a cone path

Let $P$ be a simplicial convex 3-polytope, $H$ its boundary triangle dual, and $f$ a facet. Suppose $H-f$ has a Hamiltonian path $L$. Let $U$ consist of the primal edges whose dual edges are unused by $L$.

**Criterion.** Choose a leaf $v$ of $U$ outside $f$, and let $w$ be its unique neighbor in $U$. Suppose the block of triangles containing $v$ meets an endpoint of $L$, or $\deg_P(w)\le4$. Let $D$ be the disk of boundary facets missing $v$. Then $P$ has a vertex-only Hamiltonian tetrahedralization if at least one of the following holds.

* The cell $vf$ shares a face with an endpoint cell of the bypass path constructed below.
* Some face shared by $vf$ and another cone cell admits a strict geometric $2\to3$ flip.
* A corner $z$ of $f$ is interior to $D$ and has degree four in $D$. Equivalently, all four triangles of its star in $D$ form a complete link around $z$.

The last condition works regardless of whether a face of $vf$ itself is flippable. All three conclusions also hold if any other argument gives a Hamiltonian path on the dual of the $v$-cone with just $vf$ omitted. For the first condition the endpoint must belong to the particular path being extended. If the $v$-cone consists of $vf$ alone, its single cell already suffices.

## Bypassing the leaf star

Adding one edge from $f$ to $L$ makes a spanning tree of the boundary dual. Its complementary primal edges form a spanning tree: they number one less than the number of primal vertices by Euler’s formula, and any primal cycle among them would separate dual faces on its two sides without any crossing tree edge. Restoring the unused primal edge corresponding to the added dual edge therefore gives a connected unicyclic graph $U$. All sides of $f$ belong to $U$, so its unique cycle is precisely the boundary of $f$. It has a leaf outside $f$ because a 3-polytope has vertices off that triangle.

Around any such leaf $v$, every incident edge except $vw$ is crossed by $L$. The triangles containing $v$ consequently form a contiguous block: the used crossings join their full cyclic link with just one adjacency removed. Deleting a terminal block leaves one path on the remaining triangles. Without any terminal or degree condition this deletion leaves at most two paths, so some cone always has a cover by at most three paths after $f$ is added as a singleton.

For an internal block let $vwa,vwb$ be its end triangles. The predecessor across $wa$ and successor across $wb$ must be outside this block. When $w$ has degree three both would be the same triangle $wab$, impossible on a simple path. At degree four the link of $w$ is $v,a,s,b$ in cyclic order, and these outside triangles are $was$ and $wsb$. They share the side $ws$, so putting them consecutively bridges the gap. In either positive case the remaining list gives a spanning path on $D-f$. Coning at $v$ transfers it to exactly the cone cells other than $vf$.

## Restoring the omitted cell

An endpoint adjacent to $vf$ permits immediate extension. For a strict flip, replace $vf$ and its neighbor by the three cells about the new edge. They are pairwise adjacent, and the distinct exterior faces used at the neighbor in the old path transfer to distinct new cells. Order the three cells to retain those contacts. At an endpoint just one contact is prescribed; a singleton path prescribes none. A sufficient geometric test is that a side $ab$ of $f$ be **internal in $D$** with both $a,b$ adjacent to $v$ on the hull. Then $vab$ is an internal triangle and its three true edges bound its full plane section. The two opposite tips cross its relative interior, since a crossing on an exposed edge would put both tips on that edge. A rim side of $D$ has no neighbor across it. [Section and flip argument](tree.md)

For the four-triangle star, the original cone cells form a four-cycle around $vz$. Each has at most one adjacency leaving this star: its base is on the hull, two sides meet its ring neighbors, and the remaining face is its port. Removing $vf$ leaves a three-cell path inside the star. Look at the maximal consecutive visits of the bypass path to those three cells.

If there is one visit, the [four-spoke theorem](four-spoke.md) gives a path through a retetrahedralization of the full star between any two prescribed distinct ports. With one used port choose any other port as its free end; with no used ports both ends are free. All star ports survive as whole triangles. If there are two visits, one consists of two adjacent cells and the other is a singleton. The singleton must be an end of the three-cell path inside the star. It is therefore adjacent to $vf$ in the four-cycle. It can have at most one exterior contact, so it contains an endpoint of the global bypass path. Extend that endpoint by $vf$. Three singleton visits would each require a global endpoint and are impossible. This proves the criterion even when the exterior traversal has free ends.

Nazeeh Abdul-Hadi selected the unrestricted vertex-only problem and required counterexamples to exclude all meshes. OpenAI Codex derived this sufficient leaf bypass and restoration argument. The existence of a usable bypass and restoration at every puncture remains open here. The proof is outside the Lean verification.

The [four- and five-sector omission theorem](punctured-threshold.md) extends the test, including two visits with a free endpoint and a 13-point example in which each of the three individual corner repairs fails.
