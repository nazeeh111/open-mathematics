import MarkedAutomatic
import MarkedFinish
import KernelLength

/-! The short-height branch of the Lean waste kernel. In this branch
the complete observed data have a quadratic bit bound. A successful
completion is checked independently of how its grids were proposed. -/
namespace PalletLoading.Marked.Serial
open Lines

variable {a b W H m n d K A B u v : ℕ} {boxes : Fin n → Box} {P : Waste.Board}

theorem field_width (pos : 0 < K) : Waste.fieldBits K ≤ 25*K := by
  have bound (k : ℕ) : k < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have lt : K.log2 < K := (Nat.log2_lt pos.ne').mpr (bound K)
  unfold Waste.fieldBits Waste.digits
  omega

theorem quadratic (pa : 0 < a) (ab : a ≤ b) (side : b ≤ 6*K)
    (small : H < 3*(a*b)) (length : d ≤ 25*K) (observed : m ≤ K) :
    2*K*d + charge d (H/(a*b)) m K H a ≤ 618*K^2 := by
  have q : H/(a*b) < 3 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos pa (pa.trans_le ab))).mpr small
  have row : H/a < 3*b := (Nat.div_lt_iff_lt_mul pa).mpr
    (by rw [show 3*b*a=3*(a*b) by ring]; exact small)
  have restores : (if H/(a*b) = 0 then 0 else 2*(m+2*K)*(1+H/(a*b))) ≤ 18*K := by
    split
    · exact Nat.zero_le _
    · have up := Nat.mul_le_mul (show 2*(m+2*K) ≤ 6*K by omega)
        (show 1+H/(a*b) ≤ 3 by omega)
      omega
  have costs := Nat.mul_le_mul (show 4*K+
      (if H/(a*b) = 0 then 0 else 2*(m+2*K)*(1+H/(a*b))) ≤ 22*K by omega) length
  have mix := Nat.mul_le_mul observed (show H/a ≤ 18*K by omega)
  exact (Nat.add_le_add (Nat.mul_le_mul_left (2*K) length)
    (Nat.add_le_add costs mix)).trans (le_of_eq (by ring))

theorem capsule (pa : 0 < a) (ab : a ≤ b) (side : b ≤ 6*K)
    (small : H < 3*(a*b)) (length : d ≤ 25*K) (dh : H < 2^d) (db : b < 2^d)
    (g : Good boxes W H a b) (area : W*H = n*(a*b)+K) :
    let bits := payload boxes a b W H d (marksFor boxes a b W H)
    2*K*d ≤ bits.length ∧ bits.length ≤ 618*K^2 := by
  have pb := pa.trans_le ab
  dsimp only
  constructor
  · rw [payload,List.length_append,putPairs_length,point_count pa pb g area]
    exact Nat.le_add_right _ _
  · apply (payload_length pa ab dh db g area _).trans
    exact quadratic pa ab side small length (mark_le pa pb g area)

def budgetOK (d K : ℕ) (bs : Data) : Prop :=
  2*K*d ≤ bs.length ∧ bs.length ≤ 618*K^2

instance (d K : ℕ) (bs : Data) : Decidable (budgetOK d K bs) := by
  unfold budgetOK
  infer_instance

/-- Check the guard before listing columns, vacancy positions or
field arrays. On valid kernel inputs the grid is polynomial in the
actual supplied length whenever the guard succeeds. -/
def proposeRows (P : Waste.Board) (K : ℕ) (bs : Data) :
    Option (History × List Profile) :=
  let d := Waste.fieldBits K
  if budgetOK d K bs then
    match automatic P.a P.b P.W P.H d K bs with
    | some (coords,rows,[]) => some (coords,rows)
    | _ => none
  else none

theorem size_guard {bs : Data} (size : P.Small K)
    (ok : budgetOK (Waste.fieldBits K) K bs) :
    P.W ≤ Waste.budget bs.length ∧ P.H ≤ Waste.budget bs.length ∧
    P.n ≤ Waste.budget bs.length ∧ P.b ≤ 6*bs.length := by
  have field : 0 < Waste.fieldBits K := by unfold Waste.fieldBits; omega
  have le : K ≤ bs.length := (Nat.le_trans (show K ≤ 2*K by omega)
    (Nat.le_mul_of_pos_right _ field)).trans ok.1
  have mono : Waste.budget K ≤ Waste.budget bs.length :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) 4)
  obtain ⟨x,y,count,side⟩ := size
  exact ⟨x.trans mono,y.trans mono,count.trans mono,side.trans (Nat.mul_le_mul_left _ le)⟩

/-- A valid record gives the true observed profiles and missing cells.
The original unobserved tiles partition the rest. Every removed cell
can reach the bottom by at most one turn. -/
def Evidence (P : Waste.Board) (K : ℕ) : Prop :=
  ∃ T : Fin P.n → Box, Good T P.W P.H P.a P.b ∧
    let sel := marksFor T P.a P.b P.W P.H
    let src := columns T P.a P.b P.W P.H sel
    let listed := points T P.a P.b P.W P.H sel
    let obs := (src.filter Row.marked).map Row.profile
    ∃ code : Data, budgetOK (Waste.fieldBits K) K code ∧
      proposeRows P K code = some (listed,obs) ∧
      (∀ p, p ∈ listed ↔ p ∈ missing T P.W P.H) ∧
      (∀ t, recoverOrigins P.a P.b t (column T P.a P.b P.H sel t) =
        ((firstTiles T P.b).filter (hit t P.b),(secondTiles T P.b).filter (hit t P.a))) ∧
      (∀ p ∈ (board P.W P.H).cells, ¬Removed T P.W P.H sel p ↔
        ∃ i, ¬Saved T sel i ∧ p ∈ (T i).cells) ∧
      ∀ x y, Removed T P.W P.H sel (x,y) →
        y < P.H ∧ ∃ t < P.W, sel t = true ∧
          (∀ j, min x t ≤ j → j ≤ max x t → Removed T P.W P.H sel (j,y)) ∧
          ∀ j < P.H, Removed T P.W P.H sel (t,j)

theorem evidence (pos : 0 < K) (ok : P.Ok K) (size : P.Small K)
    (small : P.H < 3*(P.a*P.b)) (digits : P.FitsBits (Waste.fieldBits K)) (g : P.Fits) :
    Evidence P K := by
  obtain ⟨-,_,pa,ab,cop,_,area⟩ := ok
  obtain ⟨dw,dh,_,db,_⟩ := digits
  have side : P.b ≤ 6*K := size.2.2.2
  have pb := pa.trans_le ab
  obtain ⟨T,good⟩ := integer_boxes (show RealPacks P.W P.H P.a P.b P.n from g)
  let code := payload T P.a P.b P.W P.H (Waste.fieldBits K) (marksFor T P.a P.b P.W P.H)
  have guard : budgetOK (Waste.fieldBits K) K code :=
    capsule pa ab side small (field_width pos) dh db good area
  refine ⟨T,good,code,guard,?_,point_iff pa pb good _,column_origins pa pb good _,
    fun _ hp => residual good hp,to_boundary pa pb good⟩
  have complete := automatic_correct pa ab cop dw dh db good area []
  dsimp only at complete
  rw [List.append_nil] at complete
  simp only [proposeRows,guard,if_true]
  unfold code
  rw [complete]

/-- The input to this statement is the ordinary five-integer problem.
Only the branch obtained by the existing Lean kernel is restricted. -/
theorem short_kernel (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (branch : Waste.kernel A B u v n = .search P)
    (small : P.H < 3*(P.a*P.b)) (packable : RealPacks A B u v n) :
    Evidence P (Waste.parameter A B u v n) := by
  obtain ⟨valid,equiv⟩ := Waste.correct (A:=A) (B:=B) hu hv hn
  have digits := Waste.kernel_bits (A:=A) (B:=B) hu hv hn
  rw [branch] at valid equiv digits
  have pos : 0 < Waste.parameter A B u v n := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  exact evidence pos valid.1 valid.2 small digits (equiv.mp packable)

abbrev Filler := Waste.Board → History → List Profile → Option (List Box)

/-- This gate verifies proposed grids. The proof makes no assumption
about the function producing them. The automatic reader is intended
for the short branch, but the post-check is sound on every branch. -/
def verify (A B u v n : ℕ) (bs : Data) (fill : Filler) : Bool :=
  match Waste.kernel A B u v n with
  | .yes => bs.isEmpty
  | .no => false
  | .search P =>
    match proposeRows P (Waste.parameter A B u v n) bs with
    | none => false
    | some (coords,rows) =>
      match fill P coords rows with
      | none => false
      | some out => checkOutput P.W P.H P.a P.b P.n out

theorem verified (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    {bs : Data} {fill : Filler} (ok : verify A B u v n bs fill = true) :
    RealPacks A B u v n := by
  apply (Waste.correct (A:=A) (B:=B) hu hv hn).2.mpr
  unfold verify at ok
  cases e : Waste.kernel A B u v n with
  | yes => trivial
  | no => simp [e] at ok
  | search P =>
    cases pr : proposeRows P (Waste.parameter A B u v n) bs with
    | none => simp [e,pr] at ok
    | some z =>
      obtain ⟨coords,rows⟩ := z
      cases done : fill P coords rows with
      | none => simp [e,pr,done] at ok
      | some out =>
        have success : checkOutput P.W P.H P.a P.b P.n out = true := by
          simpa only [e,pr,done] using ok
        exact output_sound success

#print axioms select_positions
#print axioms mark_le
#print axioms automatic_correct
#print axioms residual
#print axioms to_boundary
#print axioms quadratic
#print axioms size_guard
#print axioms short_kernel
#print axioms verified
end PalletLoading.Marked.Serial
