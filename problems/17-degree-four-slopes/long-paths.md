# Extending a fixed drawing through subdivided paths

Let S be a fixed set of k≥3 unoriented directions, and let G already have a proper drawing using S. Add finitely many paths between old vertices, using fresh, mutually disjoint interiors. Their endpoints may coincide (a closed path), and multiple paths may have the same endpoints. If each path has **at least four edges** and the final maximum degree is at most 2k, the entire graph admits a drawing in S **at the specified old vertex positions**.

Consequently one may delete all such path interiors before testing a given palette: extending and restricting give the same yes/no answer. This reduction applies even when the old graph has several components drawn together. For a degree-four graph the degree condition is automatic at every k≥3.

## Construction and clearance

At each endpoint there are 2k palette rays. Each incident edge occupies a different ray by properness. Assign distinct available rays to all the new incidences, counting a closed path twice. Add one path at a time.

Write u,v for its endpoints, and place a=u+td and b=v+we on the assigned rays, with independent small positive t,w. The segments ua and vb can be kept clear of every other existing point and every nonincident old edge by taking them short. They use free rays at the endpoints. For different endpoints use disjoint neighborhoods, and for a shared endpoint the rays are distinct, even if opposite.

Choose palette directions r,s so that r is transverse to d, s is transverse to e, and r and s are distinct. Three directions suffice: after choosing r there are at most two exclusions for s. Let z be the intersection of the r-line through a and the s-line through b. Draw u,a,z,b,v in order.

Here is why the two free parameters suffice. The two normal coordinates of z for r and s vary independently and nontrivially with t and w respectively. Since r and s are transverse, z ranges over an open parallelogram. Exclude the finitely many parameter lines for which z belongs to an old edge line or to a stub line. Also exclude any old point on the r-line through a or the s-line through b: the respective normal coordinate varies nontrivially. Finally exclude b on the r-line and a on the s-line. In the first condition varying t alone changes the r-line, and in the second varying w alone changes the s-line. These finitely many proper affine conditions cannot cover the open parameter rectangle. The remaining choices give distinct new vertices and no blockers on any new or old segment. Edge crossings away from vertices are allowed.

To get a longer path, subdivide one of the four segments at the required number of points away from its crossings. In a proper simple drawing distinct edge interiors cannot overlap in a segment, so only finitely many points are forbidden at this step.

## Three edges can suffice for an aligned pair

For distinct u,v whose joining line has a direction in S, a path of length three suffices if each endpoint has an unused palette *direction* transverse to uv. Choose one such direction at each endpoint. Intersect both lines with the same small parallel translate of the line uv. The intersections are the two new vertices. They approach u and v as the offset tends to zero. For small nonzero offset their stubs are proper, and the translated middle line avoids every old vertex except at finitely many offsets. Each new vertex avoids old segments near its endpoint because its stub uses an unused direction. This works even if the original segment uv contains an old vertex. In particular the extra hypotheses on unused directions hold at each sequential insertion when k exceeds the final maximum degree.

## Four edges are sometimes necessary

Take two old points u,v with v−u outside the finite palette. Place an isolated point a distance ε down each palette ray from each endpoint. In any proper three-edge extension, the first and last internal vertices must be closer than ε to their respective endpoints. Their connecting vector is within 2ε of v−u. For sufficiently small ε this vector has no allowed direction. This is a fixed-placement obstruction. The same graph can be freely redrawn.

Run `python3 long_paths.py` for an integer and rational replay with three slopes. The fixture first certifies that no pair of stubs can supply the middle edge of a three-edge path. It then adds two four-edge paths between the same endpoints and one four-edge closed path at an endpoint, checking all directions and vertex–segment exclusions.

## An infinite family with sharp bound six

Start with any finite collection of connected maximum-degree-four graphs of order at most eleven and add paths of length at least four subject to the degree bound. Every resulting graph admits the **same six directions**. Indeed the [order-eleven result](eleven-vertices.md) puts every starting component except K₅ in the rational five-palette S₅. The [five-point classification](six-directions.md) exhibits a rational six-palette R drawing K₅, and the [palette calculation](five-palette-pin.md) shows that R contains a linear image of S₅. Start with disjoint boxes and apply the extension theorem. Six is attained already by the known twelve-vertex union. If the starting components exclude K₅, five fixed directions suffice throughout.

The construction allows arbitrary connections among the small graphs: for example, start with isolated vertices and subdivide each edge of any quartic graph three times. The extension lemma leaves unrestricted quartic graphs as the central open case. Nazeeh Abdul-Hadi selected the problem and drawing rules. Codex derived and independently reviewed this extension proof and wrote the exact replay.
