#!/bin/sh
# Independent verification using the readers and the published data.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
build=$(mktemp -d "replay.XXXXXXXX")
trap 'rm -f "$build"/*; rmdir "$build" || echo "Empty directory left at $build" >&2' EXIT
trap 'exit 1' HUP INT TERM
compiler=${CXX:-c++}
if [ "$#" -eq 0 ]; then
    mode=full
    if [ -z "${GRAPHS17:-}" ] && ! command -v "${GENQUARTICG:-genquarticg}" >/dev/null; then
        echo "Order 17 requires genquarticg. See verification.md or use --through22." >&2
        exit 2
    fi
    limit=15
    orders='16 17 18 19 20 21 22 23'
elif [ "$#" -eq 1 ] && [ "$1" = --through22 ]; then
    mode=through22
    limit=15
    orders='16 17 18 19 20 21 22'
elif [ "$#" -eq 1 ] && [ "$1" = --small ]; then
    mode=small
    limit=9
    orders=16
else
    echo 'usage: sh verify.sh [--small | --through22]' >&2
    exit 2
fi
for name in catalogue replay strong-replay odd-replay sides port-replay junction nohex-replay; do
    echo "Building $name"
    "$compiler" -std=c++17 -O3 -Wall -Wextra "$name.cpp" -o "$build/$name"
done

# With --small, restrict streams keyed by graph6 to orders 5 to 9 and
# take the corresponding prefix of the six-terminal witnesses.
unpack() {
    gzip -dc "data/$1.gz" > "$build/$2"
    if [ "$limit" = 9 ]; then
        awk 'substr($0,1,1) <= "H"' "$build/$2" > "$build/small"
        mv "$build/small" "$build/$2"
    fi
}
compare() {
    cat "$build/$1"
    awk -v n="$limit" 'NR==1 || $1<=n' "data/$1" > "$build/expected"
    diff -u "$build/expected" "$build/$1"
}
unpack quartic.g6 all
unpack atoms.proof proof
unpack side.g6 fragments
gzip -dc data/ports.txt.gz > "$build/labels"
gzip -dc data/junction.proof.gz > "$build/middle"

# Small positive and negative controls exercise the rejection paths before
# the full census. The checker never accepts a prefix as a full proof.
reject() {
    reason=$1
    shift
    if "$@" > "$build/negative.log" 2>&1; then
        echo "Accepted bad input ($reason)" >&2
        exit 1
    fi
    grep -F "$reason" "$build/negative.log" >/dev/null || {
        cat "$build/negative.log" >&2
        exit 1
    }
}
head -n 1 "$build/all" > "$build/five"
"$build/catalogue" 5 5 "$build/one" < "$build/five"
reject 'labelled count mismatch' "$build/catalogue" 5 6 < "$build/five"
cat "$build/five" "$build/five" > "$build/twice"
reject 'isomorphic duplicate' "$build/catalogue" 5 5 < "$build/twice"
head -n 1 "$build/proof" > "$build/testproof"
"$build/replay" data/dict "$build/one" "$build/testproof"
reject 'missing proof' "$build/replay" data/dict "$build/twice" "$build/testproof"
reject 'record count' "$build/replay" data/dict "$build/one" "$build/proof"
awk 'NR==1 {$5=1; print; exit}' "$build/testproof" > "$build/tampered"
reject 'non-simple circuit' "$build/replay" data/dict "$build/one" "$build/tampered"
awk 'NR==1 {print $1,$2,0,1,$5; exit}' "$build/testproof" > "$build/short"
reject 'unmet prescribed transition' "$build/replay" data/dict "$build/one" "$build/short"
sed -n '4p' "$build/all" > "$build/seven"
awk 'NR==4 {print $1,0; exit}' "$build/proof" > "$build/noranks"
reject 'integer outside proof format' "$build/replay" data/dict "$build/seven" "$build/noranks"
head -n 1 "$build/fragments" > "$build/one-side"
echo 0 > "$build/even-label"
reject 'not an odd bit vector' "$build/port-replay" "$build/one-side" "$build/even-label"
reject 'missing bit vector' "$build/port-replay" "$build/one-side" /dev/null
reject 'missing assignments' "$build/junction" data/junction.g6 /dev/null
awk '{print $1,999999999}' data/nohex-16.cert > "$build/overlong"
reject 'overlong word' "$build/nohex-replay" 16 "$build/overlong"
"$build/strong-replay" --part "$build/sample16" < data/samples16.txt
reject 'duplicate class' "$build/strong-replay" --merge "$build/sample16" "$build/sample16"
reject 'wrong labelled mass' "$build/strong-replay" < data/samples16.txt
awk 'NR==1 {print $1,1}' data/samples16.txt > "$build/bad-size"
reject 'basis size' "$build/strong-replay" --part "$build/test16" < "$build/bad-size"
awk 'NR==3 {print $1,0,1,$4}' data/samples16.txt > "$build/one-word"
reject 'signing class left without a witness' "$build/strong-replay" --part "$build/test16" < "$build/one-word"
python3 order17.py "$build/odd-replay" "$build" --sample
reject 'wrong labelled mass' "$build/odd-replay" --merge "$build/sample17"
reject 'duplicate or unordered class' "$build/odd-replay" --merge "$build/sample17" "$build/sample17"
awk 'NR==1 {print 3; next} {print}' data/samples17.txt > "$build/small-mask"
reject 'set size' "$build/odd-replay" --part "$build/small-mask" "$build/bad17" < data/samples17.g6
awk 'NR==2 {print 1,2,$3,$3; next} {print}' data/samples17.txt > "$build/twice"
reject 'joint coverage' "$build/odd-replay" --part "$build/twice" "$build/bad17" < data/samples17.g6
awk 'NR==4 {print 0,1,$3; next} {print}' data/samples17.txt > "$build/short17"
reject 'signing class left without a witness' "$build/odd-replay" --part "$build/short17" "$build/bad17" < data/samples17.g6
echo "Checking labelled masses and selecting atoms through order $limit."
"$build/catalogue" 5 "$limit" "$build/atoms" "$build/orbits" < "$build/all" > "$build/mass.txt"
compare mass.txt
echo 'Verifying ranks, cycle partitions, signings and repairs.'
"$build/replay" data/dict "$build/atoms" "$build/proof" > "$build/coverage.txt"
compare coverage.txt
awk '$1==5 && $5==1 {ok=1} END {exit !ok}' "$build/coverage.txt"
if [ "$limit" = 15 ]; then
    echo 'Verifying order 16, including labelled mass and distinct canonical forms.'
    for part in data/strong-??.txt.gz; do
        gzip -dc "$part" >> "$build/strength"
    done
    "$build/strong-replay" < "$build/strength" > "$build/strong.txt"
    cat "$build/strong.txt"
    diff -u data/strong.txt "$build/strong.txt"
fi
echo 'Checking the six-terminal catalogue and every matching.'
reject 'marked completion mass mismatch' "$build/sides" 8 8 "$build/orbits" "$build/one-side" "$build/stub"
"$build/sides" 7 "$limit" "$build/orbits" "$build/fragments" "$build/picked" > "$build/sides.txt"
compare sides.txt
if [ "$limit" = 9 ]; then
    head -n "$(awk 'END {print NR}' "$build/picked")" "$build/labels" > "$build/small"
    mv "$build/small" "$build/labels"
fi
"$build/port-replay" "$build/picked" "$build/labels" > "$build/ports.txt"
compare ports.txt
echo 'Checking the seven rows of the short routing table in arms.tex.'
python3 arms.py "$build/picked"
echo 'Checking all graphs with two distinguished vertices.'
"$build/junction" data/junction.g6 "$build/middle" > "$build/junction.txt"
cat "$build/junction.txt"
diff -u data/junction.txt "$build/junction.txt"
for n in $orders; do
    echo "Checking completions without induced hexagons at order $n."
    "$build/nohex-replay" "$n" "data/nohex-$n.cert" > "$build/checked"
    cat "$build/checked"
    count=$(awk 'END {print NR}' "data/nohex-$n.cert")
    echo "81 root types, 56 retained, $count labelled completions checked" > "$build/expected"
    diff -u "$build/expected" "$build/checked"
done
if [ "$mode" = full ]; then
    echo 'Checking the five exceptional patterns with two signs at order 19.'
    "$compiler" -std=c++17 -O3 -Wall -Wextra apex-replay.cpp -o "$build/apex-replay"
    gzip -dc data/apex.txt.gz > "$build/apex"
    head -n 1 "$build/apex" > "$build/first-apex"
    cat "$build/first-apex" "$build/first-apex" > "$build/doubled-apex"
    reject 'duplicate key' "$build/apex-replay" data/apex.g6 "$build/doubled-apex"
    "$build/apex-replay" data/apex.g6 "$build/apex" > "$build/apex.txt"
    cat "$build/apex.txt"
    diff -u data/apex.txt "$build/apex.txt"
    python3 order17.py "$build/odd-replay" "$build"
    echo 'Full independent replay passed.'
elif [ "$mode" = small ]; then
    echo 'Small run passed. This checks only a subset of the finite results.'
else
    echo 'Replay through order 22 passed. This omits the calculations for higher orders.'
fi
