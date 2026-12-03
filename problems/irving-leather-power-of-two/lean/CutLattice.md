# Earliest saturated antichain

A cut assigns each participant an incident event, and the image of that assignment is an antichain. Since a participant’s events form a chain, all participants of any selected event must select it. Conversely, an antichain covering all participants gives just one assignment. When every event has a participant, that assignment recovers the entire antichain.

For two cuts A and B, choose the earlier event at each participant. Write x and y for two choices with x ≤ y. If x came from A at participant p, then y is at most A's event at its own participant q. Hence A(p) ≤ A(q). The antichain property gives A(p) = A(q), so y ≤ x. The same reasoning applies when x came from B. The chosen events thus form a cut, and any coordinatewise lower bound is below it. In a finite instance with at least one cut, taking the meet over all cuts gives a unique coordinatewise earliest cut.

`CutLattice.lean` proves the meet and its greatest-lower-bound property for arbitrary partial orders. It proves uniqueness of the earliest cut in finite instances given a single cut witnessing existence. The formal objects are assignments and their images. The correspondence to stable-marriage rotation cuts uses the participant-chain property described above.

Run `lake env lean CutLattice.lean` from this directory with its pinned dependencies.
