import StripThirteen

namespace StripPruning

/-- Check a bounded interval of four-letter codes so each kernel proof can
release the expressions it reduced before moving to the next interval. -/
def segment (pred : Nat → Bool) (base len : Nat) :=
  (List.range len).all (fun i => pred (base+i))

theorem join {p : Nat → Bool} {a m n : Nat} (left : segment p a m=true)
    (right : segment p (a+m) n=true) : segment p a (m+n)=true := by
  apply List.all_eq_true.mpr; intro i hi
  have h:=List.mem_range.mp hi
  by_cases small : i<m
  · exact List.all_eq_true.mp left i (List.mem_range.mpr small)
  · have q:=List.all_eq_true.mp right (i-m) (List.mem_range.mpr (by omega))
    simpa only [show a+m+(i-m)=a+i by omega] using q

def tests (e f : Nat → Nat) (before : Nat) (st : Round) (w : Nat) :=
  !before.testBit w || rowOK st (e w) (f w) w

theorem checked_segments {e f : Nat → Nat} {before : Nat} {st : Round}
    (seeds : st.forward.testBit 364 && st.backward.testBit 364)
    (body : segment (tests e f before st) 0 6561=true) : checked e f before st=true := by
  exact Bool.and_eq_true_iff.mpr ⟨seeds,by simpa only [segment,Nat.zero_add,tests] using body⟩

end StripPruning
