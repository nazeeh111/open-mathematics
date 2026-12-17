import Stride

/-! At length 170 the same ordinary lag, namely 168, excludes the
two possible common spacings three and four. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 7000000
set_option Elab.async false
noncomputable section

variable {d e : ℕ} {x y : Golay.Row} {G : Data d e} {u h s : ℤ}

lemma lag168 {a:R} (ins : a.support ⊆ sites 170) (z : a 1=0) :
    (a*rev a) 168=a 0*a 168 := by
  rw [mul_comm, sumOn _ _ _ _ ins, sum_eq_single (0:ℤ)]
  · rw [add_zero]
  · intro i hi hn
    by_cases w : i=1
    · rw [w,z,zero_mul]
    have l:=mem_sites.mp hi
    have bad : 168+i∉sites 170 := by rw [mem_sites];omega
    have r : a (168+i)=0 := by
      by_contra nz
      exact bad (ins (Finsupp.mem_support_iff.mpr nz))
    rw [r,mul_zero]
  · intro no
    exact False.elim (no (mem_sites.mpr (by omega)))

lemma absent {a:R} {j:ℤ} (c : oneClass h j a) {i:ℤ} (no : ¬ h ∣ i-j) :
    a i=0 := by
  by_contra w
  exact no (c i (Finsupp.mem_support_iff.mpr w))

lemma three_four (hx : Golay.binary 170 x) (hy : Golay.binary 170 y)
    (hc : Golay.complementary 170 x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints 170 x y u G) (k : h=3 ∨ h=4)
    (c : concentrated h s G.a G.b) : False := by
  obtain ⟨j,p,q⟩:=c
  have start : G.U 0≠0 := by
    have t : G.U 0=1 ∨ G.U 0= -1:=G.fst.1
    omega
  have f:=of_class p q start
  have m : G.U 2≠0 ↔ G.U 167=0 :=
    mirror (by decide) hx hy hc hu rhs (i:=2) (by decide)
  have g : h∣2-j ∨ h∣2-(s+j) ∨ h∣167-j ∨ h∣167-(s+j) := by
    by_cases w : G.U 2≠0
    · rcases of_class p q w with a|b
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (of_class p q (fun eq => w (m.mpr eq))))
  have cases : (¬h ∣ 1-j) ∧ (¬h ∣ 1-(s+j)) ∧
      ((¬h ∣ 0-j) ∧ (¬h ∣ 168-j) ∨ (¬h ∣ 0-(s+j)) ∧ (¬h ∣ 168-(s+j))) := by
    rcases k with rfl|rfl <;> omega
  have left := absent p cases.1
  have right := absent q cases.2.1
  have miss : G.U 1=0 := by
    change G.a 1+G.b 1=0
    rw [left,right,add_zero]
  have t : G.U 1≠0 ↔ G.U 168=0 :=
    mirror (by decide) hx hy hc hu rhs (i:=1) (by decide)
  have occupied : G.U 168≠0 := fun eq => t.mpr eq miss
  change G.a 168+G.b 168≠0 at occupied
  change G.a 0+G.b 0≠0 at start
  obtain ⟨a,b⟩:=inside (by decide) hx hy hc hu rhs
  have val : gram G.a G.b 168=0 := by
    rw [G.g,←Nat.cast_mul,AddMonoidAlgebra.natCast_def,
      AddMonoidAlgebra.single_apply,if_neg (by decide)]
  change (G.a*rev G.a) 168+(G.b*rev G.b) 168=0 at val
  rw [lag168 a left,lag168 b right] at val
  rcases cases.2.2 with r|r
  · rw [absent p r.1,zero_mul,zero_add] at val
    have := absent p r.1
    have := absent p r.2
    rcases mul_eq_zero.mp val with z|z <;> omega
  · rw [absent q r.1,zero_mul,add_zero] at val
    have := absent q r.1
    have := absent q r.2
    rcases mul_eq_zero.mp val with z|z <;> omega

#print axioms three_four
end
end GolaySpacing
