import CornerWord

/-! After building CornerWord, run
    lake env lean -DwarningAsError=true "$PWD/CornerReplay.lean"
The guards execute the verifier on the 78-bit example. A rejected word
does not exclude larger packings in the unrestricted problem. -/
namespace PalletLoading.CornerWord.Replay

def opening : String := include_str "../corner-83.bits"

def accepts (s : String) (n : ℕ) : Bool :=
  let a := s.toList.toArray
  a.all (fun c => c == '0' || c == '1') &&
    CornerWord.check 41 41 4 5 n (m:=a.size) (fun i => a[i] == '1')

#guard opening.length == 78
#guard accepts opening 83
#guard !accepts opening 84
#guard !accepts (opening ++ "0") 83
#guard !accepts ("1" ++ opening.drop 1) 83
#guard !accepts ("X" ++ opening.drop 1) 83
#guard !accepts (opening.drop 1) 83

end PalletLoading.CornerWord.Replay

