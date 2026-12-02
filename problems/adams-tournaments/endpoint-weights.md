# An exact weighted comparison on vertex deletions

Let u → v be an arc. For distinct a,b in a tournament G let S(a,b;G) count all positive-length simple paths between them, in either direction. Put

$$w(x)=\tfrac12\big(S(u,x;T-v)+S(v,x;T-u)\big), \qquad x\ne u,v.$$

The total cycle change on reversing u → v is the sum of w(x) over two-edge shortcuts u → x → v minus the sum of w(x) over two-edge returns v → x → u. Vertices with identical relations to u and v contribute zero. Every weight is at least one.

To verify this identity, write R=T−{u,v}. In R let Kᵢⱼ count all simple directed paths from i to j, with Kᵢᵢ=1 for the trivial path. Let s and t be the zero-one indicator columns for out-neighbors of u and v in R. The gained and lost cycles have counts sᵀK(1−t) and tᵀK(1−s), by specifying the ordered interior of the path between the endpoints. On putting m=(s+t)/2, subtraction gives

$$(s-t)^\mathsf{T} K(1-m)+m^\mathsf{T}K(s-t).$$

The coefficient of sₓ−tₓ is exactly w(x): a path between x and u in T−v either begins with an arc from u followed by a path in R ending at x, or ends with an arc to u after a path in R starting at x. The trivial path supplies the direct edge. The same formula holds with v in place of u. In particular the weights depend only on R and s+t. Reassigning which of u,v beats each disagreeing vertex preserves the weights.

This recovers the shortcut-free case and shows where a proof by comparing just the two numbers of intermediates loses information. To obtain a general descent theorem by this route one still needs to force a negative weighted sum at some edge; positivity of the weights does not synchronize the comparisons for different edges.
