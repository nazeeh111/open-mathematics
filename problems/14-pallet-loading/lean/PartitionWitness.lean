import SupportChecker

/-! Verifying opposed price inequalities on the ordinary real-coordinate
problem.  A common scaling turns the two residue periods into one.
The capacities are recomputed by the Euclidean recursion in SupportPeak. -/

namespace PalletLoading.Partition
open AxisChange Support Lines

variable {W H a b M N q p r s c d n k l : ℕ}

def residue (M N c d : ℕ) : ℕ :=
  min (M%c * (N%d)) ((c-M%c)*(d-N%d))

private theorem scale (h : FitsInto W a b M q p) (d : ℕ) :
    FitsInto W a b (M*d) (q*d) (p*d) := by
  intro i j f
  simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right d (h i j f)

private theorem correction (M N c d : ℕ) :
    residue M N c d * (c*d) ≤ bar (M*d) (N*c) (c*d) := by
  have ex : (M*d)%(c*d) = M%c*d := by rw [Nat.mul_mod_mul_right]
  have ey : (N*c)%(c*d) = N%d*c := by rw [mul_comm c d,Nat.mul_mod_mul_right]
  unfold bar residue
  rw [ex,ey,← Nat.sub_mul c]
  rw [show c*d-N%d*c=(d-N%d)*c by rw [Nat.sub_mul,mul_comm c d]]
  refine le_min ((Nat.mul_le_mul_right _ (min_le_left _ _)).trans ?_)
    ((Nat.mul_le_mul_right _ (min_le_right _ _)).trans ?_) <;> exact le_of_eq (by ring)

/-- Write k for the number of a by b tiles.
Support.Compatible takes the two counts in the reverse order. -/
theorem modular_test (ok : Compatible W H a b l k)
    (row : FitsInto W a b M q p) (col : FitsInto H a b N s r)
    (hc : 0<c) (hd : 0<d) (A : c∣q ∨ d∣r) (B : c∣p ∨ d∣s) :
    k*(q*r)+l*(p*s)+residue M N c d ≤ M*N := by
  have mult (u v : ℕ) (h : c∣u ∨ d∣v) : c*d∣u*d ∨ c*d∣v*c := by
    rcases h with h|h
    · exact Or.inl (mul_dvd_mul_right h _)
    · right
      rw [mul_comm c d]
      exact mul_dvd_mul_right h _
  have hp := Nat.mul_pos hc hd
  have g := ok _ _ _ _ _ _ _ hp (scale row d) (scale col c) (mult _ _ B) (mult _ _ A)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [add_mul]
  refine (add_le_add le_rfl (correction M N c d)).trans ?_
  calc
    _ = l*(p*d*(s*c))+k*(q*d*(r*c))+bar (M*d) (N*c) (c*d) := by ring
    _ ≤ (M*d)*(N*c) := g
    _ = _ := by ring

/-- Raw price data and residue periods. Use c=d=1 for the area test.
The two corrected modes take c=q and d=s, or c=p and d=r. -/
structure Test where
  q : ℕ
  p : ℕ
  r : ℕ
  s : ℕ
  c : ℕ
  d : ℕ

abbrev Test.Valid (f : Test) : Prop :=
  0<f.c ∧ 0<f.d ∧ (f.c∣f.q ∨ f.d∣f.r) ∧ (f.c∣f.p ∨ f.d∣f.s)

def Test.first (f : Test) := f.q*f.r
def Test.second (f : Test) := f.p*f.s

def Test.limit (f : Test) (W H a b : ℕ) : ℕ :=
  let X := wall W a b f.q f.p
  let Y := wall H a b f.s f.r
  X*Y-residue X Y f.c f.d

theorem Test.bound {f : Test} (hf : f.Valid) (ha : 0<a) (hb : 0<b)
    (ok : Compatible W H a b l k) :
    k*f.first + l*f.second ≤ f.limit W H a b := by
  have h := modular_test (M:=wall W a b f.q f.p) (N:=wall H a b f.s f.r) ok
    ((wall_le_iff ha hb).mp le_rfl) ((wall_le_iff ha hb).mp le_rfl)
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  unfold Test.limit Test.first Test.second
  dsimp only
  omega

/-- Weighted tests give a rational upper bound as soon as the two
combined coefficients coincide. A single test may be used twice. -/
theorem pair {f g : Test} {i j : ℕ}
    (ha : 0<a) (hb : 0<b) (hf : f.Valid) (hg : g.Valid)
    (eq : i*f.first+j*g.first=i*f.second+j*g.second)
    (fit : RealPacks W H a b n) :
    n*(i*f.first+j*g.first) ≤ i*f.limit W H a b + j*g.limit W H a b := by
  obtain ⟨o,_,ok⟩ := compatible ha hb fit
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left i (Test.bound hf ha hb ok))
    (Nat.mul_le_mul_left j (Test.bound hg ha hb ok)))
  calc
    _ = count o true*(i*f.first+j*g.first)+count o false*(i*f.first+j*g.first) := by
      rw [← Nat.add_mul, Nat.add_comm (count o true), split o]
    _ = count o true*(i*f.first+j*g.first)+count o false*(i*f.second+j*g.second) := by
      rw [eq]
    _ ≤ _ := le_of_eq (by ring)

def reject (W H a b n : ℕ) (f g : Test) (i j : ℕ) : Bool :=
  decide (0<a ∧ 0<b ∧ f.Valid ∧ g.Valid ∧ i*f.first+j*g.first=i*f.second+j*g.second ∧
    i*f.limit W H a b+j*g.limit W H a b < n*(i*f.first+j*g.first))

theorem reject_sound {f g : Test} {i j : ℕ} (yes : reject W H a b n f g i j = true) :
    ¬RealPacks W H a b n := by
  simp only [reject,decide_eq_true_eq] at yes
  obtain ⟨ha,hb,hf,hg,eq,bad⟩ := yes
  exact fun fit => Nat.not_le_of_gt bad (pair ha hb hf hg eq fit)

/-- The lighter prices in the text and the tilted prices from the
general generator both certify the same negative instance. -/
theorem hand : reject 13 14 3 5 12 ⟨2,3,5,3,3,5⟩ ⟨3,5,1,1,1,1⟩ 2 1 = true := by
  decide

theorem generated : reject 13 14 3 5 12 ⟨2,3,75,46,3,75⟩ ⟨3,5,1,1,1,1⟩ 2 12 = true := by
  decide

#print axioms modular_test
#print axioms pair
#print axioms reject_sound
#print axioms hand
#print axioms generated

end PalletLoading.Partition
