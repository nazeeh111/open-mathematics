# What a failure in dimension sixteen would imply

Assume A gives an order-sixteen failure over F₅. By [the order-fifteen result](../small-covers/distance.md) this is a least counterexample. The labels are the coordinate and output bases. The [proper-flat lemma](../dimension14/geometry.md) and the four-circuit quotient give girth at least five. Indeed rank-two slack excludes triangles and parallel pairs, and compressing two pairs of a four-circuit along the intersection of their spans gives two-arboric images by the slack-two bound on proper preimages. Ordinary AJT in rank fifteen then lifts.

The same geometry excludes six in rank four. All proper subspaces of rank at least three have slack at least three. In rank three use girth, in rank four use the six-label exclusion, and in each rank r≥5 use [contraction of a slack-two flat](../small-covers/slack.md) since 16−r+1≤12. The new one-extra-form theorem applies. As in the [weight-seven descent](../small-covers/slack.md#seventh-weight-direction), a weight-seven direction would leave a two-arboric inactive list on H/D, with one extra form h, in dimension thirteen. Its size including h is 26. Any positive surplus must be one, attained in rank at most twelve. The local one-extra-form theorem and ordinary affine extension solve it. Together with the [short-direction argument](../short-directions.md), which excludes smaller weights in any least counterexample over F₅, this gives evaluation distance at least eight.

Use the [order-fourteen split equations](../dimension14/README.md) with n=16, primal distance eight, dual distance five, and W[16,16]=0. For k=5,6 minimize the sum of dual counts with positive total weight at most k, counting off-diagonal entries twice. At scale 10⁴⁰ the lower numerators are respectively

* 65489956967650882874352820236594622496768
* 248636698517570023631475289086497990377472

Since each projective word has four nonzero multiples, **at least two five-circuits and seven projective dependencies of weight at most six** are necessary. Run after the order-fourteen replay, from this directory.

```sh
python3 ../dimension14/verify_cross14.py n16-8-5.json ../dimension14/.replay/single.json order16-five
python3 ../dimension14/verify_cross14.py n16-8-6.json ../dimension14/.replay/single.json order16-six
```

Compress any five-circuit by any pair/triple split as in [dimension fifteen](../dimension15/README.md#reduction-to-ranks-eleven-and-twelve). Its span is closed by the six-label exclusion. Merging gives 29 labels in rank fourteen with surplus at most one by slack three on proper preimages. Thus **one-extra avoidance fails first in rank thirteen or fourteen**. If any two five-circuits meet in at least two labels, choose a shared pair for the compression. A relation on at most four labels survives, so the first failure must be in rank thirteen. Indeed a first failure in fourteen would force this quotient to have girth at least five by the minimal-maximizer, proper-flat and four-circuit arguments. Consequently if rank thirteen holds, all five-circuits in a failure are pairwise disjoint or meet in one position. The lower counts above do not force a larger intersection.
