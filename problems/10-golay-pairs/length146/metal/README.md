# Metal enumeration at length 146

The Metal kernel receives the same balanced radix-511 CRT table as the independent native solver. Each GPU thread processes one orbit index and computes its affine space of lifts modulo the cube of $1+z^{73}$. It tests the first 36 ordinary defect coefficients for each lift. The [reciprocity proof](../README.md) explains why these suffice. The host sends every retained orbit to the native solver, which checks complete, unwrapped polynomial products and restores both orders. The driver solves the integer sign equations for every emitted pair. A kernel dimension above the direct GPU limit sends the entire fiber to the CPU.

The search covers the half-open interval $[0,34{,}092{,}088{,}321)$ in shards of $2^{23}$ representatives, including the shorter final shard. Each device batch returns a status for each dispatched index. The host initializes every output to an invalid sentinel, checks all returned ranges, and writes the affine-dimension histogram, lift count and candidate indices. The Python coordinator checks the arithmetic totals, replays each candidate, and writes a hash-pinned log and receipt. A completed run also records the counts across the complete domain.

Run from the parent `length146` directory on a Mac with Metal and Clang. The native-only route in the [parent instructions](../README.md) supports other platforms.

~~~sh
mkdir -p .run/metal
python3 crt73.py .run/crt73.tsv
clang++ -O3 -std=c++17 -fobjc-arc metal/metal146.mm -framework Metal -framework Foundation -o .run/metal/metal146
c++ -std=c++17 -O3 folded73.cpp -o .run/folded73
python3 metal/run_metal146.py .run/metal-full --binary .run/metal/metal146 --cpu .run/folded73 --table .run/crt73.tsv
~~~

For a small end-to-end control, add `--begin 13193539754 --end 13193539769 --shard 6 --batch 4` and use a separate result directory. This interval has 15 orbit representatives, six inconsistent systems, 13 affine lifts, and four ordered selectors that fail modulo eight. With `--max-dimension 0` the same sign result also exercises CPU fallback. A repeated invocation with identical parameters checks and resumes the saved prefix.

The [independent Metal arithmetic tests](../review_metal.py) compare carryless products and full fibers against arbitrary-width polynomial arithmetic, including forced fallback. The [archive replay](../metal_archive.py) independently reconstructs candidate fibers, compares ordinary masks and sign decisions, and checks the coverage and the overlapping native shard records.
