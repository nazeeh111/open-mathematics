import PeakDecision

/-! Replay of the physical certificate, intended for
    lake env lean -DwarningAsError=true "$PWD/PeakReplay.lean"
The guards execute the verifier. The mathematical conclusions are
proved independently in PeakOptimal and PeakDecision. -/
namespace PalletLoading.Central.Replay
def exampleBits : String := include_str "../peak-26.bits"

def accepts (s : String) (n : ℕ) : Bool :=
  let v := s.toList.toArray
  v.all (fun c => c == '0' || c == '1') &&
    Stream.check 2860598462502 411563 19 27438 n (m:=v.size) (fun i => v[i] == '1')

#guard exampleBits.length == 3177
#guard accepts exampleBits 2258328796832
#guard !accepts exampleBits 2258328796833
#guard !accepts (exampleBits ++ "0") 2258328796832
#guard !accepts ("0" ++ exampleBits.drop 1) 2258328796832
#guard !accepts ("X" ++ exampleBits.drop 1) 2258328796832
#guard !accepts (exampleBits.drop 1) 2258328796832

end PalletLoading.Central.Replay
