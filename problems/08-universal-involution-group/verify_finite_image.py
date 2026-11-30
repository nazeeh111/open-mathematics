"""Replay the class-ten finite-image certificates from the result directory."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--gap", default="gap", help="GAP executable")
    args.add_argument("--gap-root", help="optional GAP -l argument for ANUPQ")
    options = args.parse_args()
    here = Path(__file__).resolve().parent
    gap = [options.gap]
    if options.gap_root:
        gap.extend(["-l", options.gap_root])
    gap.extend(["-q", "-b", "-T", "-x", "4096", "-c"])

    def replay(filename, final_check, setup=""):
        print("Checking", filename, flush=True)
        code = setup + f'Read("{filename}");; {final_check}; Print("G4-CHECK-PASSED\\n"); ForceQuitGap(0);'
        result = subprocess.run(gap + [code], cwd=here, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        if (result.returncode or "Error," in result.stdout
                or "Syntax error" in result.stdout
                or "G4-CHECK-PASSED" not in result.stdout.splitlines()):
            raise SystemExit(result.stdout)
        return result.stdout

    replay("substitution_probe.g", 'if Length(spPool)<>31752 then Error("missing relators"); fi')
    replay("class9_equal_parity.g",
           'if Length(epT)*Length(epWords)<>131072 or Size(epG)<>2^268 then Error("bad equal-parity coverage"); fi',
           'EqualParityClassTen:=true;; ')
    replay("fibre5_basis.g",
           'if Length(G4FibrePartners)<>12 or Length(G4FibreDefects)<>0 then Error("marked fibre failure"); fi')
    # The quadratic mixed case imports and checks class10_derived_probe.g first.
    replay("class10_mixed_quadratic.g", 'if Length(mqActive)<>0 then Error("mixed quadratic failure"); fi')
    replay("class10_marked_tail.g", 'if Length(mtBad)<>0 then Error("marked tail failure"); fi')
    table = replay("class10_mixed_probe.g", 'if C10MixedResult<>[768,768,33792,0] then Error("mixed cubic failure"); fi')
    with tempfile.TemporaryDirectory(dir=here) as directory:
        path = Path(directory) / "weight-four-table.txt"
        path.write_text(table)
        subprocess.run([sys.executable, str(here / "class10_mixed_weight4.py"), str(path)],
                       cwd=here, check=True)
    print("All class-ten pair families passed. The certified finite image has order 2^268.")


if __name__ == "__main__":
    main()
