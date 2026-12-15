import Coverage
import Erase

namespace Legendre.Erase
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem coverShift : ∀ c : ZMod 333, 154*(22*c)+c = 22*c ∨
    148*c=111 ∨ 148*c=222 ∨ 3*(148*c)=111 ∨ 3*(148*c)=222 := by decide

theorem noShift {x : UnitIndex → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (mass : ∑ i, x i = 1) (inv : ∀ i, erased x (i+111) = erased x i) : False := by
  have eq : ∀ i, x (i+111) = x i := by
    intro i
    by_contra ne
    have unmask : erased x i = x i := if_neg (fun h => ne h.1.symm)
    have p := (inv i).trans unmask
    unfold erased at p
    split at p
    · have s := hx i
      omega
    · exact ne p
  have h := fixed_center x mass (Equiv.addRight 111) 1 111 (fun i => by rw [one_mul]; rfl) eq
  rw [one_mul] at h
  exact (show (111:UnitIndex) ≠ 0 by decide) (add_eq_left.mp h.symm)

theorem normalize {x : UnitIndex → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (mass : ∑ i, x i = 1) (hm : Multiplier (erased x) 154) :
    ∃ d, Fixed (erased (fun i => x (i+d))) 154 := by
  obtain ⟨c,f⟩ := hm
  have four (i : UnitIndex) : erased x (i+148*c) = erased x i := by
    have e : i+148*c = 154*(154*(154*(154*i+c)+c)+c)+c := by
      have k : (154:UnitIndex)^4 = 1 := by decide
      have v : 1+(154:UnitIndex)+154^2+154^3 = 148 := by decide
      calc
        _ = 154^4*i+(1+154+154^2+154^3)*c := by rw [v,k,one_mul]
        _ = _ := by ring
    rw [e,f,f,f,f]
  have twelve (i : UnitIndex) : erased x (i+3*(148*c)) = erased x i := by
    rw [show i+3*(148*c)=i+148*c+148*c+148*c by ring,four,four,four]
  have stop (t : UnitIndex) (p : ∀ i, erased x (i+t) = erased x i)
      (v : t=111 ∨ t=222) : False := by
    apply noShift hx mass
    intro i
    rcases v with rfl|rfl
    · exact p i
    · exact (congrArg (erased x) (show i+111=i+222+222 by
         rw [add_assoc,show (222:UnitIndex)+222=111 by decide])).trans
        ((p (i+222)).trans (p i))
  rcases coverShift c with fixed | a | b | a | b
  · refine ⟨22*c,?_⟩
    have move (i d : UnitIndex) : erased (fun j => x (j+d)) i = erased x (i+d) := by
      unfold erased
      dsimp only
      rw [add_right_comm i 111 d, add_right_comm i 222 d]
    intro i
    rw [move,move,show 154*i+22*c=154*(i+22*c)+c by
      rw [mul_add,add_assoc,fixed],f]
  · exact (stop _ four (Or.inl a)).elim
  · exact (stop _ four (Or.inr b)).elim
  · exact (stop _ twelve (Or.inl a)).elim
  · exact (stop _ twelve (Or.inr b)).elim

theorem translated (x : UnitIndex → ℤ) (d s : UnitIndex) :
    corr (fun i => x (i+d)) s = corr x s :=
  (sum_congr rfl fun i _ => congrArg (fun j => x (i+d) * x j)
    (add_right_comm i s d)).trans
    (Equiv.sum_comp (Equiv.addRight d) (fun i => x i * x (i+s)))

/-- Even if both constant-triple masks may be translated independently,
the multiplier 154 is impossible. -/
theorem noFourthAffine {a b : UnitIndex → ℤ} (h : IsPair a b)
    (u : Multiplier (erased a) 154) (v : Multiplier (erased b) 154) : False := by
  obtain ⟨d,hd⟩ := normalize (fun i => (h.1 i).1) h.2.1 u
  obtain ⟨e,he⟩ := normalize (fun i => (h.1 i).2) h.2.2.1 v
  have p : IsPair (fun i => a (i+d)) (fun i => b (i+e)) :=
    ⟨fun i => ⟨(h.1 (i+d)).1,(h.1 (i+e)).2⟩,
      (Equiv.sum_comp (Equiv.addRight d) a).trans h.2.1,
      (Equiv.sum_comp (Equiv.addRight e) b).trans h.2.2.1, fun s ne =>
        (congrArg₂ (· + ·) (translated a d s) (translated b e s)).trans (h.2.2.2 s ne)⟩
  exact noFourth p ⟨hd,he⟩

end Legendre.Erase
