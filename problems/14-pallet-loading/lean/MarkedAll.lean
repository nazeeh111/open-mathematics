import MarkedKernel

/-! Every search board has H/(ab) strictly below 30a. This yields an
unconditional cubic bound on the binary data for one automatic sweep.
The existence proof still leaves the completion algorithm separate. -/
namespace PalletLoading.Marked.Serial
open Lines

variable {a b d H m n K A B u v : ℕ} {P Q : Waste.Board}

private theorem cut_rotated (ord : P.H ≤ P.W) (pa : 0 < Q.a) (pb : 0 < Q.b)
    (branch : P.cut K = .search Q) :
    Q.H/(Q.a*Q.b) < 30*Q.a := by
  unfold Waste.Board.cut at branch
  split at branch
  · contradiction
  split at branch
  · contradiction
  next notLong =>
    split at branch
    next tall =>
      have eq := Waste.Outcome.search.inj branch
      subst Q
      have upper := Nat.div_le_div_right (c:=P.a*P.b) ord
      have q := (Nat.le_div_iff_mul_le (Nat.mul_pos pa pb)).mpr tall
      unfold Waste.Board.Long at notLong
      dsimp only at notLong
      omega
    next low =>
      split at branch
      next =>
        have eq := Waste.Outcome.search.inj branch
        subst Q
        dsimp only at pa pb ⊢
        have q : P.H/(P.a*P.b) < 3 :=
          (Nat.div_lt_iff_lt_mul (Nat.mul_pos pa pb)).mpr (by omega)
        omega
      next => contradiction

private theorem result_rotated {plan : Waste.Plan} (pa : 0 < Q.a) (pb : 0 < Q.b)
    (branch : plan.outcome P K = .search Q) :
    Q.H/(Q.a*Q.b) < 30*Q.a := by
  unfold Waste.Plan.outcome at branch
  have order : (plan.result P K).sort.H ≤ (plan.result P K).sort.W := min_le_max
  exact cut_rotated order pa pb branch

theorem kernel_height (pa : 0 < P.a) (pb : 0 < P.b)
    (branch : Waste.kernel A B u v n = .search P) :
    P.H/(P.a*P.b) < 30*P.a := by
  unfold Waste.kernel Waste.calculate at branch
  dsimp only at branch
  split at branch
  next =>
    split at branch
    next => split at branch <;> contradiction
    next =>
      split at branch
      · exact result_rotated pa pb branch
      · contradiction
  next => contradiction

theorem cubic (pa : 0 < a) (ab : a ≤ b) (side : b ≤ 6*K)
    (height : H/(a*b) < 30*a) (length : d ≤ 25*K) (observed : m ≤ K) :
    2*K*d + charge d (H/(a*b)) m K H a ≤ 28230*K^3 := by
  have size : a ≤ 6*K := ab.trans side
  have pos : 0 < K := by omega
  have sq : K ≤ K*K := Nat.le_mul_of_pos_left K pos
  have large : H < 30*a*(a*b) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos pa (pa.trans_le ab))).mp height
  have row : H/a ≤ 1080*(K*K) := by
    have z : H/a < 30*a*b := (Nat.div_lt_iff_lt_mul pa).mpr
      (by rw [show 30*a*b*a=30*a*(a*b) by ring]; exact large)
    exact z.le.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 30 size) side).trans
      (le_of_eq (by ring)))
  have restores : (if H/(a*b) = 0 then 0 else 2*(m+2*K)*(1+H/(a*b))) ≤ 1080*(K*K) := by
    split
    · exact Nat.zero_le _
    · exact (Nat.mul_le_mul (show 2*(m+2*K) ≤ 6*K by omega)
        (show 1+H/(a*b) ≤ 180*K by omega)).trans (le_of_eq (by ring))
  have costs := Nat.mul_le_mul (show 4*K+
      (if H/(a*b) = 0 then 0 else 2*(m+2*K)*(1+H/(a*b))) ≤ 1084*(K*K) by omega) length
  have coords := Nat.mul_le_mul (show 2*K ≤ 2*(K*K) by omega) length
  exact (Nat.add_le_add coords (Nat.add_le_add costs (Nat.mul_le_mul observed row))).trans
    (le_of_eq (by ring))

def sweepCap (P : Waste.Board) (K : ℕ) : ℕ :=
  if P.H < 3*(P.a*P.b) then 618*K^2 else 28230*K^3

def unpack (P : Waste.Board) (K : ℕ) (bs : Data) : Option (History × List Profile) :=
  if 2*K*Waste.fieldBits K ≤ bs.length ∧ bs.length ≤ sweepCap P K then
    match automatic P.a P.b P.W P.H (Waste.fieldBits K) K bs with
    | some (coords,rows,[]) => some (coords,rows)
    | _ => none
  else none

/-- On a search branch, all positions for a completion can be recovered
from one bit stream. The accompanying cover and path statements apply
to the resulting set of observations. -/
theorem every_search (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (branch : Waste.kernel A B u v n = .search P)
    (packable : RealPacks A B u v n) :
    let k := Waste.parameter A B u v n
    ∃ T : Fin P.n → Box, Good T P.W P.H P.a P.b ∧
    let sel := marksFor T P.a P.b P.W P.H
    let src := columns T P.a P.b P.W P.H sel
    let listed := points T P.a P.b P.W P.H sel
    let obs := (src.filter Row.marked).map Row.profile
    ∃ code : Data, 2*k*Waste.fieldBits k ≤ code.length ∧
      code.length ≤ sweepCap P k ∧ unpack P k code = some (listed,obs) ∧
      (∀ p, p ∈ listed ↔ p ∈ missing T P.W P.H) ∧
      (∀ t, recoverOrigins P.a P.b t (column T P.a P.b P.H sel t) =
        ((firstTiles T P.b).filter (hit t P.b),(secondTiles T P.b).filter (hit t P.a))) ∧
      (∀ p ∈ (board P.W P.H).cells, ¬Removed T P.W P.H sel p ↔
        ∃ i, ¬Saved T sel i ∧ p ∈ (T i).cells) ∧
      ∀ x y, Removed T P.W P.H sel (x,y) →
        y < P.H ∧ ∃ t < P.W, sel t = true ∧
          (∀ j, min x t ≤ j → j ≤ max x t → Removed T P.W P.H sel (j,y)) ∧
          ∀ j < P.H, Removed T P.W P.H sel (t,j) := by
  let k := Waste.parameter A B u v n
  have pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  obtain ⟨valid,equiv⟩ := Waste.correct (A:=A) (B:=B) hu hv hn
  have digits := Waste.kernel_bits (A:=A) (B:=B) hu hv hn
  rw [branch] at valid equiv digits
  obtain ⟨dw,dh,_,db,_⟩ : P.FitsBits (Waste.fieldBits k) := digits
  obtain ⟨ok,size⟩ : P.Ok k ∧ P.Small k := valid
  obtain ⟨-,_,pa,ab,cop,_,area⟩ := ok
  have pb := pa.trans_le ab
  have side : P.b ≤ 6*k := size.2.2.2
  obtain ⟨T,g⟩ := integer_boxes
    (show RealPacks P.W P.H P.a P.b P.n from equiv.mp packable)
  let sel := marksFor T P.a P.b P.W P.H
  let code := payload T P.a P.b P.W P.H (Waste.fieldBits k) sel
  have lo : 2*k*Waste.fieldBits k ≤ code.length := by
    unfold code
    rw [payload,List.length_append,putPairs_length,point_count pa pb g area]
    exact Nat.le_add_right _ _
  have hi : code.length ≤ sweepCap P k := by
    unfold sweepCap
    split
    next small => exact (capsule pa ab side small (field_width pos) dh db g area).2
    next =>
      exact (payload_length pa ab dh db g area sel).trans
        (cubic pa ab side (kernel_height pa pb branch) (field_width pos) (mark_le pa pb g area))
  refine ⟨T,g,code,lo,hi,?_,point_iff pa pb g _,column_origins pa pb g _,
    fun _ hp => residual g hp,to_boundary pa pb g⟩
  have complete := automatic_correct pa ab cop dw dh db g area []
  dsimp only at complete
  rw [List.append_nil] at complete
  change unpack P k code = some _
  rw [unpack,if_pos ⟨lo,hi⟩]
  unfold code sel
  rw [complete]


/-- This verifier reads through the automatic selector and checks the
result of any proposed completion by its grid coordinates. -/
def check (A B u v n : ℕ) (bs : Data) (fill : Filler) : Bool :=
  match Waste.kernel A B u v n with
  | .yes => bs.isEmpty
  | .no => false
  | .search P =>
    match unpack P (Waste.parameter A B u v n) bs with
    | none => false
    | some (coords,rows) =>
      match fill P coords rows with
      | none => false
      | some out => checkOutput P.W P.H P.a P.b P.n out

theorem check_sound (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    {bs : Data} {fill : Filler} (ok : check A B u v n bs fill = true) :
    RealPacks A B u v n := by
  apply (Waste.correct (A:=A) (B:=B) hu hv hn).2.mpr
  unfold check at ok
  cases e : Waste.kernel A B u v n with
  | yes => trivial
  | no => simp [e] at ok
  | search P =>
    cases pr : unpack P (Waste.parameter A B u v n) bs with
    | none => simp [e,pr] at ok
    | some z =>
      obtain ⟨coords,rows⟩ := z
      cases done : fill P coords rows with
      | none => simp [e,pr,done] at ok
      | some out =>
        have success : checkOutput P.W P.H P.a P.b P.n out = true := by
          simpa only [e,pr,done] using ok
        exact output_sound success

#print axioms kernel_height
#print axioms cubic
#print axioms every_search
#print axioms check_sound
end PalletLoading.Marked.Serial
