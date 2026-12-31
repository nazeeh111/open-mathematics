# Four and five boundary contacts in Lean

The file [RadiusTwo.lean](RadiusTwo.lean) proves a statement about arbitrary finite decompositions into labelled pieces. Its word for a path lists its entrance and exit. For example, `0213` means two disjoint paths, one joining 0 to 2, the other joining 1 to 3. Every path must have two distinct ends. A closed component inside a patch invalidates the proposed cover.

## What is proved

* The type `Patch` records constructions of two kinds and the actual number of rim edges in each. The zero-width four-port piece consists of two optional wires. A single column consists of two triangles. Larger four-port pieces join two nonempty ones or attach a triangle between a four-port piece and a five-port piece. The five-port leaf is a triangle with an optional wire. A larger five-port piece combines three children and a triangle. Its total width must be positive.
* `transferSound` proves for an arbitrary checked transition table that each matching in its output comes from an enabled row whose individual ports pass the contraction test. Every transition used in the induction has such a check in the Lean kernel. The conclusion is existence. The argument does not require the tables to enumerate every possible geometric route.
* `complete` is simultaneous induction over both kinds of piece. It produces a derivation of certified covers using the actual child pieces. The width used to look up the finite cases is zero, one or at least two. The inductive width itself has no upper bound. `fivePorts` places the certified five-port result in a list of 22 distinct records. A record contains a width class, a mask of covers, and two auxiliary masks that a parent can use for a wheel.
* `fullFour` proves that every four-port piece of width at least two supports all six single paths and both noncrossing pairings, `0123` and `0213`. A choice of cover may use different wheel replacements from another choice on the same input.
* `markedOpening` joins one triangle to that piece and supplies all three choices of two end contacts. `greenEnd` gives the six single paths through the four-port remainder. `redEnd` gives at least one single path from an upper port to a lower port through the three pieces at a red end whenever their combined width is positive.

The geometric argument in the paper supplies the decomposition, identifies the admissible wheels, and converts an abstract cover into a positive-volume face-to-face mesh of the given realization. Lean does not prove those steps or the unrestricted existence statement.

## How to read a transition

The four ports are ordered as $pa,pb,ra,rb$ and the five ports as $pa,pb,ya,zb,yz$. In a `Labels` entry the list for each piece renames its local ports. The names 0 through 4 are external. Each repeated name from 5 through 10 identifies a side shared by two pieces. Contracting this side either uses neither local end or joins the two incident paths. An unmatched end or a new closed component fails the test. A successful row gives exactly the claimed external pairs.

The list `menu` assigns one bit to each pair on five labels, then to each pairing on a four-subset, then to the empty matching. Codes on fewer labels use the same list. A complete profile is a union of bits. The mask 183 selects the six single pairs on four ports. The mask 126 selects the six upper-to-lower single pairs on five ports. A zero gate input signifies an absent piece. It differs from the one-bit code for the empty matching of the optional wires.

Both auxiliary masks are stored in the final orientation in Lean. The program [profiles.py](profiles.py) stores the right auxiliary mask in reflected coordinates. [compare.py](compare.py) reverses this convention before comparing the records. It independently reads all 410 rows of the nine tables, uses the Python path-tracing routine on the labels, and compares the results on 1,451 five-port compositions, 65 nonempty four-port attachments and 197 choices of the three end pieces. Several different compositions give the same five-port record. The 65 tests of attachment use each possible input record once for each allowed nonempty width combination.

## Replay

From the directory containing these files, with Lean 4.19.0 and Python 3.10 or newer, run

~~~sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true RadiusTwo.lean
python3 -B profiles.py
python3 -B compare.py
~~~

The Lean file is self-contained apart from the standard library. It reads no Python results. The final declarations print their axiom dependencies. The finite proofs use `decide +kernel`. The graph interpretation and the complete proof of the geometric hypotheses are given separately in the article.
