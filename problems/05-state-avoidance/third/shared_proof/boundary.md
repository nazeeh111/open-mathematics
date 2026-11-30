# Boundary densities for a gate on one shared cycle

Let $\mathbb Z_m$ be the outer cycle and let $q$ be the target fixed by the rotation letter $b$. The gate letter $a$ sends $q$ to $0$ and sends the cycle positions to $\{q,0,x,y\}$, with distinct anchors $0,x,y$. Assume the full gate image is $A=\{q,0,x,y\}$ and that some word over $a,b$ avoids $q$. Write $F$ for the set of tape positions colored $q$, $H=\mathbb Z_m\setminus F$, $f=|F|$, and $v=\min H$. All exponents below use representatives in $[0,m-1]$.

This proves avoidance within $2m$ in the two boundary cases $f=m/2$ for even $m$ and $f=(m+1)/2$ for odd $m$. The initial gate gives $A$. A phase $t$ means applying $b^t a$ to the current image, at cost $t+1$. From $A$, the tape is read at $t,t+x,t+y$ and $q$ contributes $0$. From $T_z=\{q,0,z\}$, the tape is read at $t,t+z$ and $q$ contributes $0$. From $P=\{q,0\}$, phase $v$ avoids $q$. In particular, $v\le f$. Because both colors $x$ and $y$ must occur on the tape, $f\le m-2$.

If any phase from $A$ avoids $q$, its total cost including the initial gate is at most $m+1$. If any phase from $A$ reaches $P$, the initial gate and both phases cost at most $m+v+2\le 2m$. Henceforth assume neither event occurs. Each phase from $A$ then reads one or two entries colored $q$. The number of double phases is $3f-m$ by counting reads of $q$ over all $m$ phases. In a double phase the remaining read has color $z=x$ or $y$ and the successor is $T_z$.

For each outer anchor $z$ define

$$
B_z=H\cap(H-z), \qquad C_z=F\cap(F-z).
$$

A phase in $B_z$ avoids $q$ from $T_z$ and a phase in $C_z$ reaches $P$ from $T_z$. By taking complements and using translation invariance,
$|C_z|-|B_z|=2f-m$.

## Even cycle

Suppose $m=2k$ and $f=k$, so $k\ge2$. There are $k$ double phases. If $B_x$ and $B_y$ are both nonempty, take the earliest double phase $t\le k$, producing some $T_z$. Its first direct avoidance phase $u\in B_z$ satisfies $u\le m-1$. The total cost is at most $t+u+3\le 3k+2\le 2m$.

Otherwise let $z$ be a gap with $B_z=\varnothing$ and let $w$ be the other anchor. The sets $H$ and $H-z$ are disjoint of size $k$, so translation by $z$ interchanges $F$ and $H$. At every phase, exactly one of the positions $t,t+z$ has color $q$.

Consider any tape position $r\in H$. At each of the full-image phases $r,r-z$, the first two reads at offsets $0,z$ consist of one $q$ and the color at $r$. The third read is at $r+w$ or $r-z+w$. Translation by $z$ interchanges $F$ and $H$, so exactly one of these is in $F$. Thus one phase is double and has the color at $r$ as its sole non-$q$ read. If the tape has a position colored $0$, that double phase produces $P$, against the standing assumption. Hence every position in $H$ has color $x$ or $y$. In particular, if both gaps have empty $B_z$, every phase from either triple produces one of the two triples. Phases from $A$ produce $A$ or one of the two triples, and there would be no avoidance. This contradicts the hypothesis.

Therefore $B_w$ is nonempty. A tape position colored $w$ exists and the previous construction supplies a double phase $t$ producing $T_w$. Pick $u\in B_w$. If $|B_w|\ge2$, choose $u\le m-2$. If $|B_w|=1$, its unique $u$ differs from $t$ because $t+w\in F$ for the constructed double phase, whereas $u+w\in H$. Either way $t+u\le 2m-3$. The initial gate and the two phases cost at most $2m$.

## Odd cycle

Suppose $m=2k+1$ and $f=k+1$. The rank condition gives $k\ge2$. There are $k+2$ double phases, so the earliest double phase $t$ satisfies $t\le k-1$. Let it produce $T_z$. If $B_z$ is nonempty, the initial gate, phase $t$ and a phase from $B_z$ cost at most $(k-1)+(m-1)+3\le 2m$.

If $B_z=\varnothing$, then $C_z$ consists of a single phase $j$. The initial gate and phases $t,j,v$ cost $t+j+v+4$. The separate estimates are $t\le k-1$, $j\le 2k$, and $v\le k+1$. Thus the bound $2m$ follows unless the nonnegative deficits satisfy

$$
(k-1-t)+(2k-j)+(k+1-v)\le 1.
$$

If $v=k+1$, then $F=[0,k]$ and $H=[k+1,2k]$. The nonzero differences of two elements of $H$ are the residues of $\pm1,\ldots,\pm(k-1)$. Since $B_z$ is empty, $z$ is either $k$ or $k+1$. Their $C_z$ phases are respectively $0$ and $k$, so neither has $j\ge 2k-1$. This rules out $v=k+1$ under the deficit condition.

The only remaining case has $v=k$, $t=k-1$ and $j=2k$. As $0,\ldots,k-1$ and $j$ belong to $F$, this forces $F=[-1,k-1]$ modulo $m$. The same difference argument gives $z\in\{k,k+1\}$. Their unique $C_z$ phases are respectively $2k$ and $k-1$, so $z=k$. Write $w$ for the other anchor. Because the first double phase equals $k-1$ and there are $k+2$ double phases, all phases in $[k-1,2k]$ are double. The pair of reads at offsets $0,z$ contains exactly one $q$ except at $j=2k$, where both reads are $q$. Consequently the third read has color $q$ exactly in the phases $[k-1,2k-1]$. This says $F-w=[k-1,2k-1]$, hence $w=k+1$. Here one can match the unique initial positions of the two proper cyclic intervals.

Take a tape position $r$ colored $w$. It lies in $H=[k,2k-1]$, so $r$ itself is a double phase. The read at offset $0$ in that phase supplies $w$, yielding $T_w$. Its pair-producing phase is $k-1$, since both offsets $0,w$ then lie in $F$. The initial gate and phases $r,k-1,v$ have total cost

$$
r+(k-1)+k+4\le (2k-1)+(k-1)+k+4=2m .
$$

The remaining case occurs at $m=5$ with $x=2$, $y=3$ and tape $(q,q,y,x,q)$. Its first double phase is $t=1$ and gives $T_x$. Using $j=4$ and $v=2$ from that triple would cost 11. Starting with the double phase $r=2$ instead gives $T_y$, followed by $j=1$ and $v=2$ for a total cost of 9.
