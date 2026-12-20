#!/bin/sh
# Run with lake env sh replay.sh or with an already prepared LEAN_PATH.
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
  *"version 4.33.1,"*|*"version 4.33.1 "*) ;;
  *) echo "Expected Lean 4.33.1" >&2; exit 2 ;;
esac
tree=$(mktemp -d "$PWD/replay.XXXXXX")
echo "Writing only to $tree"
export LEAN_PATH="$tree:${LEAN_PATH:-}"
for module in ChainPacking PathBridge Splice DenseCuts Intervals Estimates RankGap Backwards RunMoment ShortReturns Components Marked ScoreGram MarkedTest ScoreInterval ScaleCut BalanceSigns Span Selection Sparse Shell Accept; do
    echo "$module"
    lean -o "$tree/$module.olean" "$module.lean" > "$tree/$module.log" 2>&1 || {
        cat "$tree/$module.log"
        exit 1
    }
    if [ "$module" != Accept ] && [ -s "$tree/$module.log" ]; then
        cat "$tree/$module.log"
        exit 1
    fi
done
diff -u axioms.txt "$tree/Accept.log"
echo "Compiled all twenty-two modules and matched the axiom report."
