# A repeated cell that admits no direct incident flip

A Hamiltonian cycle in the square of a dual graph allows a step between tetrahedra at graph distance two. Replacing each such step by the two face-adjacencies can visit one tetrahedron twice. The following example blocks an attempt to split that prescribed repeated visit by one incident 2-to-3, 3-to-2, or octahedral 4-to-4 move. Its tetrahedralization already has a Hamiltonian cycle.

Use two apices and five rim points, indexed cyclically, with integer coordinates.

| Point | x | y | z |
| --- | ---: | ---: | ---: |
| a | 0 | 0 | 10000 |
| c | 0 | 0 | −10000 |
| v₀ | −3 | −5 | 1 |
| v₁ | 1 | −5 | 2 |
| v₂ | 1 | 5 | 4 |
| v₃ | −3 | 5 | 8 |
| v₄ | −6 | 0 | 16 |

The ten triangles on one apex and a cyclically consecutive rim pair are exactly the supporting facets, by the determinant check below. No four of the points are coplanar. Pulling from $a$ cones to the five facets missing $a$, giving cells $T_i=acv_iv_{i+1}$. Their dual graph is the cycle $C_5$. In its square, the cyclic order $0,2,4,1,3$ is Hamiltonian. Each jump has exactly one common neighbor, so its expansion goes twice around $0,1,2,3,4$. In particular $T_1$ is visited twice, without any immediate reversal.

Only the faces $acv_1$ and $acv_2$ of $T_1$ are interior. A 2-to-3 move across a shared triangular face requires the segment joining the two opposite vertices to pass through its relative interior. Indeed, the replacement uses that entire segment as an edge; to pass from one old tetrahedron into the other inside their union, it must cross their common face. Project to the $xy$ plane, write $O$ for the image of $a,c$, and put a bar over projected points. The first triangle projects to the segment $O\bar v_1$. The chord $\bar v_0\bar v_2$ intersects its supporting line at $(-1/3,5/3)=-\bar v_1/3$, outside the projected triangle. Likewise the chord $\bar v_1\bar v_3$ intersects the line $O\bar v_2$ at $(-1/3,-5/3)=-\bar v_2/3$. Both moves fail. The only interior edge is $ac$, and all five tetrahedra contain it. A 3-to-2 move needs a degree-three interior edge, and a 4-to-4 swap of an octahedral diagonal needs an interior edge of degree four.

The example leaves open strategies that change the square cycle or change other tetrahedra first. Here $0,1,2,3,4$ itself gives an immediate solution of the original path problem. Run the exact check with `python3 check_jump.py`. [Verifier](check_jump.py)
