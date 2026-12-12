# Reproduce the search

Start in the parent directory after the public replays described there. Use a C++20 compiler supporting 128-bit unsigned integers. The verification step is independent of this search.

```sh
c++ -std=c++20 -O3 search/context.cpp -o .work/context
python3 -B search/export.py .work/replayed/c22.json.gz .work/slots
for d in 3 4 5 6 7 8 9
do
  if ! test -f ".work/ctx$d.moves"
  then
    .work/context 5000 < ".work/slots/$d.txt" > ".work/ctx$d.tmp" &&
      mv ".work/ctx$d.tmp" ".work/ctx$d.moves" || exit 1
  fi
done
python3 -B search/refine.py .work/replayed/c22.json.gz .work/ctx .work/first.json.gz
python3 -B search/run.py .work/first.json.gz .work/context .work/refine 6 6 7 8 9
python3 -B verify.py .work/refine/best.json.gz
```

The initial ordered source is cycle 22. Preserve its factor order. Each subsequent round interns factors in order of occurrence in its own book. The first pass stores proposals by width. Later passes store completed move sets under a digest of the book, engine, scoring implementation and node budget. Preserve these files to resume. Use a fresh directory when changing the first input or algorithm. The C++ program also accepts start and end row indices after its per-class node budget.

For a row and target slot, list rows separated only at that slot. An added point must evade each such row whose target conflicts with it. Choose a remaining coordinate to separate each conflict, intersecting its permitted control points with the complement of the other factor's closed neighborhood. Search across arbitrary sets of control coordinates. If the new point conflicts with one original target point, restrict the change to a favorable parity of the other coordinates. Partition the remaining product by the first control condition that fails. The part passing all controls receives the substitution. Pure insertions can be appended directly.

The search keeps one proposal per row, then processes proposals in score order and checks separation between fresh parts. The first pass accepted 1, 35, 150 and 643 changes at widths six through nine. The second stage used up to six more passes, stopping a width when no proposal was found. The common width-seven book displaced both special cases by dominance. Exact terminal evaluation also favored the common width-nine book in the final selection. These finite searches establish existence only. The numerical tie-breaking and search limits have no role in the proof.
