import ChainVerification

/-!
# Exact local acceptance

For a sound table of earlier children, the node checks succeed exactly when
there is a wall split, a legal choice of runs and a simultaneous feasible
ordering. This gives a local converse to soundness. It assumes the encoded
runs are given and says nothing about finding or shortening them.
-/
namespace PalletLoading.ChainRuns
open ChainOrder Chains

variable {a b W H f d R T : ℕ} {rs : List Run} {table : List Entry}
variable {u : Sides} {v : Node}

/-- The inverse coefficients obey the single extended Euclidean identity. -/
def Sides.Bezout (u : Sides) : Prop :=
  (u.a : ℤ)*u.invA + (u.b : ℤ)*u.invB = 1

theorem sides_identity (coprime : a.Coprime b) : (sides a b).Bezout := by
  change (a : ℤ)*a.gcdA b + (b : ℤ)*a.gcdB b = 1
  rw [← Nat.gcd_eq_gcd_ab, coprime.gcd_eq_one]
  rfl

theorem normalized_identity (ha : 0 < a) (b : ℕ) :
    let g := a.gcd b
    (sides (min (a/g) (b/g)) (max (a/g) (b/g))).Bezout := by
  have cop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
  dsimp only
  rcases le_total (a/a.gcd b) (b/a.gcd b) with h|h
  · rw [min_eq_left h, max_eq_right h]
    exact sides_identity cop
  · rw [min_eq_right h, max_eq_left h]
    exact sides_identity cop.symm

theorem Sides.Bezout.flip (h : u.Bezout) : u.flip.Bezout := by
  simp only [Sides.Bezout, Sides.flip, add_comm] at h ⊢
  exact h

theorem wall_residue {x y : ℤ} (bez : (a : ℤ)*x + (b : ℤ)*y = 1)
    (bound : f < a) (wall : W = f*b + a*R) :
    ((W : ℤ)*y % (a : ℤ)).toNat = f := by
  have calcW : (W : ℤ)*y = f + (a : ℤ)*((R : ℤ)*y - (f : ℤ)*x) := by
    rw [wall, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    calc
      _ = (f : ℤ)*((a : ℤ)*x + (b : ℤ)*y) +
        (a : ℤ)*((R : ℤ)*y - (f : ℤ)*x) := by ring
      _ = _ := by rw [bez, mul_one]
  rw [calcW, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

/-- Any split in the prescribed ranges is the one recovered by the verifier. -/
theorem split_exact (bez : u.Bezout) (hf : f < u.a) (hd : d < u.b)
    (hw : v.w = f*u.b + u.a*R) (hh : v.h = d*u.a + u.b*T) :
    evaluate u table v = inspect u.a u.b v.w v.h f d R T table v.runs := by
  have fx := wall_residue bez hf hw
  have fy := wall_residue (a := u.b) (b := u.a) (x := u.invB) (y := u.invA)
    (by rw [add_comm]; exact bez) hd hh
  have rx : (v.w - f*u.b)/u.a = R := by
    rw [hw, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left R (by omega)]
  have ty : (v.h - d*u.a)/u.b = T := by
    rw [hh, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left T (by omega)]
  simp only [evaluate, fx, fy, rx, ty]

private theorem grid_multiple (A : Arrangement a b f d W H rs) :
    a*b ∣ (∑ i, area (A.layout.grid i)) := by
  apply Finset.dvd_sum
  intro i _
  rcases A.layout.aligned (Or.inl A.aligned) i with ⟨x,y⟩|⟨x,y⟩
  · exact Nat.mul_dvd_mul x y
  · rw [Nat.mul_comm a b]
    exact Nat.mul_dvd_mul x y

/-- The division and nonnegativity checks follow from the geometric
partition once the child capacities fit. -/
theorem loss_exact (A : Arrangement a b f d W H rs)
    (fit : ∀ r ∈ rs, childValue table Entry.count r * (a*b) ≤ fee a b f d r.move) :
    loss a b f d table rs ≤ W*H ∧ (W*H - loss a b f d table rs) % (a*b) = 0 := by
  have parts := A.layout.partition_area
  rw [A.gap_area, ← total_loss _ _ _ fit] at parts
  change (∑ i, area (A.layout.grid i)) +
    (loss a b f d table rs + total rs (childValue table Entry.count) * (a*b)) = W*H at parts
  rw [← parts, Nat.add_left_comm, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,
    Nat.mod_eq_zero_of_dvd (dvd_add (grid_multiple A) (dvd_mul_left _ _))⟩

/-- Width, height and area tests that involve the geometry of a single gap. -/
private theorem dimensions (A : Arrangement a b f d W H rs) {r : Run} (hr : r ∈ rs) :
    width a b f r.move ≤ W ∧ height a b d r.move ≤ H := by
  obtain ⟨i,rfl⟩ := A.represented r hr
  have fit := A.layout.within (.inr i)
  change (A.layout.gap i).x + (A.layout.gap i).w ≤ W ∧
    (A.layout.gap i).y + (A.layout.gap i).h ≤ H at fit
  rw [← (A.dim i).1, ← (A.dim i).2]
  omega

/-- Legal record syntax and simultaneous realizability of the moves.
The references are checked in the given child-first order. -/
def Local (a b W H f d R T : ℕ) (table : List Entry) (rs : List Run) : Prop :=
  0 < a ∧ 0 < b ∧ f < a ∧ d < b ∧ W = f*b+a*R ∧ H = d*a+b*T ∧
  (∀ r ∈ rs, 0 < r.copies ∧ r.copies ≤ W+H+W*H ∧ Sign a b f d r.move ∧
    childOK W H (width a b f r.move) (height a b d r.move) table r = true) ∧
  ∃ ys, ys.Perm ((occurrences rs).map Run.move) ∧ Realizable a b R T ys

theorem inspect_iff (t : Good a b table) :
    (∃ e, inspect a b W H f d R T table rs = some e) ↔ Local a b W H f d R T table rs := by
  constructor
  · rintro ⟨e,ok⟩
    simp only [inspect] at ok
    split at ok
    · rename_i passed
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, runOK] at passed
      obtain ⟨⟨⟨⟨ha,hb,hf,hd,hw,hh⟩,runs⟩,cost⟩,_⟩ := passed
      have pos := fun r hr => (runs r hr).1.1
      have sign : ∀ r ∈ rs, Sign a b f d r.move := fun r hr => (runs r hr).1.2.2.2.2.1
      refine ⟨ha,hb,hf,hd,hw,hh,?_,(exists_order_iff ha hb pos sign).mpr cost⟩
      exact fun r hr => ⟨pos r hr, (runs r hr).1.2.1, sign r hr, (runs r hr).2⟩
    · contradiction
  · rintro ⟨ha,hb,hf,hd,hw,hh,runs,order⟩
    subst W H
    have pos := fun r hr => (runs r hr).1
    have sign := fun r hr => (runs r hr).2.2.1
    have cost := (exists_order_iff ha hb pos sign).mp order
    obtain ⟨A⟩ := arrange ha hb pos sign cost
    have fit : ∀ r ∈ rs, childValue table Entry.count r * (a*b) ≤ fee a b f d r.move :=
      fun r hr => (child_sound t (runs r hr).2.2.2).bound
    have paid := loss_exact A fit
    simp only [inspect]
    rw [if_pos]
    · exact ⟨_,rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, runOK]
    refine ⟨⟨⟨⟨ha,hb,hf,hd,trivial,trivial⟩,?_⟩,cost⟩,paid⟩
    intro r hr
    have dim := dimensions A hr
    exact ⟨⟨pos r hr, (runs r hr).2.1, dim.1, dim.2, sign r hr, fit r hr⟩, (runs r hr).2.2.2⟩

/-- No externally supplied inverse or wall coefficient is required. -/
theorem evaluate_iff (bez : u.Bezout) (t : Good u.a u.b table) :
    (∃ e, evaluate u table v = some e) ↔
      ∃ f d R T, Local u.a u.b v.w v.h f d R T table v.runs := by
  constructor
  · intro h
    unfold evaluate at h
    exact ⟨_,_,_,_,(inspect_iff t).mp h⟩
  · rintro ⟨f,d,R,T,localOK⟩
    have good := localOK
    obtain ⟨_,_,hf,hd,hw,hh,_⟩ := good
    rw [split_exact bez hf hd hw hh]
    exact (inspect_iff t).mpr localOK

#print axioms normalized_identity
#print axioms split_exact
#print axioms loss_exact
#print axioms inspect_iff
#print axioms evaluate_iff

end PalletLoading.ChainRuns
