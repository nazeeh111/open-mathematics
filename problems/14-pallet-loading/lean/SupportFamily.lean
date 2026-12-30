import SupportObstruction
import SupportExample

/-! The two examples persist on unbounded, coprime dimensions.
Multiply all lengths by t and add one to the second tile side. On a
wall of original length W add room for exactly W/b such increments.
Taking t larger than that count preserves the full fitting relation. -/

namespace PalletLoading.Support
open AxisChange

variable {W H a b t k l A B c d : ℕ}

theorem perturb (hb : 0<b) (ht : W/b<t) (i j : ℕ) :
    i*a+j*b≤W ↔ i*(a*t)+j*(b*t+1)≤W*t+W/b := by
  rw [show i*(a*t)+j*(b*t+1)=(i*a+j*b)*t+j by ring]
  constructor
  · intro h
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h) ((Nat.le_div_iff_mul_le hb).mpr (by omega))
  · intro h
    by_contra bad
    have g := Nat.mul_le_mul_right t (show W+1≤i*a+j*b by omega)
    rw [add_mul,one_mul] at g
    omega

theorem primitive (h : a∣t) : Nat.Coprime (a*t) (b*t+1) := by
  have f : Nat.Coprime t (b*t+1) := by rw [Nat.coprime_mul_right_add_right]; simp
  have g : Nat.Coprime (t^2) (b*t+1) :=
    (Nat.coprime_pow_left_iff (by decide : 0<2) t (b*t+1)).mpr f
  exact g.coprime_dvd_left (by rw [pow_two]; exact Nat.mul_dvd_mul h dvd_rfl)

/-- The relaxed feasible splits are invariants of the two fitting profiles. -/
theorem invariant (w : ∀ i j : ℕ, i*a+j*b≤W ↔ i*c+j*d≤A)
    (h : ∀ i j : ℕ, i*a+j*b≤H ↔ i*c+j*d≤B) :
    Compatible W H a b k l ↔ Compatible A B c d k l := by
  constructor
  · intro p X Y u v r s m hm x y
    exact p X Y u v r s m hm (fun i j z => x i j ((w i j).mp z))
      (fun i j z => y i j ((h i j).mp z))
  · intro p X Y u v r s m hm x y
    exact p X Y u v r s m hm (fun i j z => x i j ((w i j).mpr z))
      (fun i j z => y i j ((h i j).mpr z))

/-- Both walls and both primitive tile dimensions are unbounded.
All these inputs have the same real and relaxed thresholds, 34 and 35. -/
theorem gap_family (ht : 4<t) (div : 3∣t) :
    Nat.Coprime (3*t) (5*t+1) ∧
    (∀ n, RealPacks (24*t+4) (22*t+4) (3*t) (5*t+1) n ↔ n≤34) ∧
    (∀ n, (∃ k l, k+l=n ∧ Compatible (24*t+4) (22*t+4) (3*t) (5*t+1) k l) ↔ n≤35) := by
  have x := perturb (W:=24) (a:=3) (b:=5) (t:=t) (by decide) ht
  have y := perturb (W:=22) (a:=3) (b:=5) (t:=t) (by decide) ht
  refine ⟨primitive div,?_,?_⟩
  · intro n
    exact (AxisChange.equivalent (by decide) (by decide) (by omega) (by omega)
      x y).symm.trans (Gap.exact_count n)
  · intro n
    rw [← Gap.relaxed_count n]
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr_right (fun _ => (invariant x y).symm)

/-- On another unbounded primitive family a common replacement can
never reject the count 15, while a pair of independent changes does. -/
theorem separation_family (ht : 3<t) (div : 3∣t) :
    Nat.Coprime (3*t) (4*t+1) ∧
    (∀ n, RealPacks (14*t+3) (13*t+3) (3*t) (4*t+1) n ↔ n≤14) ∧
    (∀ X Y u v m, 0<m → (m∣u ∨ m∣v) →
      FitsInto (14*t+3) (3*t) (4*t+1) X u v → FitsInto (13*t+3) (3*t) (4*t+1) Y u v →
      15*(u*v)+Lines.bar X Y m ≤ X*Y) ∧
    ∃ p q, verify (14*t+3) (13*t+3) (3*t) (4*t+1) 15 p q=true := by
  have x := perturb (W:=14) (a:=3) (b:=4) (t:=t) (by decide) ht
  have y := perturb (W:=13) (a:=3) (b:=4) (t:=t) (by decide) ht
  refine ⟨primitive div,?_,?_,?_⟩
  · intro n
    exact (AxisChange.equivalent (by decide) (by decide) (by omega) (by omega)
      x y).symm.trans (Fourteen.exact_count n)
  · intro X Y u v m hm sides w h
    exact Fourteen.all_common hm sides (fun i j r => w i j ((x i j).mp r))
      (fun i j r => h i j ((y i j).mp r))
  · apply (verify_iff (by omega) (by omega)).mpr
    rintro ⟨k,l,e,ok⟩
    exact (verify_iff (by decide) (by decide)).mp
      ⟨_,_,Fourteen.conflict.2.2⟩ ⟨k,l,e,(invariant x y).mpr ok⟩

#print axioms perturb
#print axioms primitive
#print axioms invariant
#print axioms gap_family
#print axioms separation_family
end PalletLoading.Support
