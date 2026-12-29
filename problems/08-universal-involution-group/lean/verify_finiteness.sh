#!/bin/sh
# Build the ordinary argument from source, then replay the local declarations.
set -eu
cd "$(dirname "$0")"
compiler=${LEAN:-lean}
version=$("$compiler" --version)
printf '%s\n' "$version"
case "$version" in
  *'version 4.19.0,'*) ;;
  *) echo "Expected the Lean 4.19.0 toolchain." >&2; exit 1 ;;
esac
mkdir -p .lake
build=$(mktemp -d "$PWD/.lake/ordinary.XXXXXXXX")
printf 'Clean build directory %s\n' "$build"
export LEAN_PATH="$build"
export LEAN_NUM_THREADS=1
for m in Universal Residual CayleyPaths CayleyRelators ColourDescent \
    PerfectCentralizer HypercentralImage FiniteCollection CentralGeneration \
    BinaryExponent ElementaryOrbit OrbitSwitch OrbitPolarization TripleIdentities \
    OrbitTail TreeRules GuardRules HyperRules BaseTail IntermediateTail MarkedTail \
    MarkedBlocks ThreeBasis ParityBlockBridge SeedReduction OrdinarySeed \
    SmallComplement ComplementCode ComplementWitness ComplementChart \
    ComplementCoverage RefinementWord Finiteness FinitenessAudit
do
    printf 'Building %s\n' "$m"
    "$compiler" -j1 -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
"$compiler" -j1 --run Replay.lean FinitenessAudit \
    UniversalInvolutionGroup.gen_ne_one \
    UniversalInvolutionGroup.g4_mark_distinct \
    UniversalInvolutionGroup.g4_generated \
    UniversalInvolutionGroup.ColourDescent.seed \
    UniversalInvolutionGroup.ColourDescent.Small.complement \
    UniversalInvolutionGroup.g4_nilpotent \
    UniversalInvolutionGroup.g4_binary_exponent \
    UniversalInvolutionGroup.g4_finite \
    UniversalInvolutionGroup.four_mark_finite \
    UniversalInvolutionGroup.Model.refinement_square \
    UniversalInvolutionGroup.Model.refinement_relation
