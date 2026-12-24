import TripLag

/-! For every normalized LP(333), one sign choice gives variation of that
combination on triples in all three residue classes. -/
namespace Legendre.Trip
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def moved (a : SignWord) (k : X) : SignWord := fun i => a (i+k)

theorem corr_moved (a : SignWord) (k i : X) : corr (moved a k) i = corr a i := by
  simp only [corr,moved]
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun j => a j*a (j+i))]
  apply sum_congr rfl
  intro j _
  exact congrArg (fun t => a (j+k) * a t) (add_right_comm j i k)

theorem move_full {a b : SignWord} (h : Full a b) (k : X) :
    Full (moved a k) (moved b k) :=
  ⟨fun i => h.1 (i+k),fun i => h.2.1 (i+k), fun i => by
    rw [corr_moved,corr_moved,h.2.2]⟩

theorem negate_full {a b : SignWord} (h : Full a b) : Full a (-b) := by
  refine ⟨h.1, fun i => ?_,fun s => ?_⟩
  · rcases h.2.1 i with v|v <;> simp [v]
  · simpa [corr] using h.2.2 s

theorem move_class {x : SignWord} {t : M} (h : ConstantOn x t) {k : X} {u : M}
    (hk : u+tag k=t) : ConstantOn (moved x k) u := by
  intro i hi
  change x (i+k)=x (i+111+k)
  rw [add_right_comm i 111 k]
  exact h (i+k) (by rw [map_add,hi,hk])

theorem at_one {a b : SignWord} (h : Full a b) (pos : ConstantOn (a-b) 1)
    {s : M} (neg : ConstantOn (a+b) s) (hs : s=1 ∨ s= -1) : False := by
  have r : part a 1=part b 1 := agree h.1 h.2.1 (by rw [map_one]; exact pos)
  rcases hs with rfl|rfl
  · exact both_frozen h r (oppose h.1 h.2.1 (by rw [map_one];exact neg))
  · exact distinct_frozen h r (oppose h.1 h.2.1 (by rw [map_neg,map_one]; exact neg))

theorem at_two {a b : SignWord} (h : Full a b) {s t : M}
    (pos : ConstantOn (a-b) s) (neg : ConstantOn (a+b) t)
    (ht : t-s=0 ∨ t-s=1) : False := by
  let k : X := ((s-1).val : X)
  have hk : tag k = s-1 := by
    dsimp only [k]
    rw [map_natCast,ZMod.natCast_zmod_val]
  apply at_one (move_full h k) (s:=t-(s-1))
  · exact move_class pos (k:=k) (by rw [hk];ring)
  · exact move_class neg (k:=k) (by rw [hk];ring)
  · have u : ∀ s t : M, t-s=0 ∨ t-s=1 → t-(s-1)=1 ∨ t-(s-1)= -1 := by decide
    exact u s t ht

/-- Neither the sums nor any multiplier is used in this formulation. -/
theorem no_two {a b : SignWord} (h : Full a b) (s t : M)
    (pos : ConstantOn (a-b) s) (neg : ConstantOn (a+b) t) : False := by
  have v : ∀ s t : M, (t-s=0 ∨ t-s=1) ∨ (s-t=0 ∨ s-t=1) := by decide
  rcases v s t with g|g
  · exact at_two h pos neg g
  · exact at_two (negate_full h) (s:=t) (t:=s) (by simpa using neg)
      (by simpa only [sub_eq_add_neg] using pos) g

def Varies (w : SignWord) := ∀ k : M, ∃ i : X, tag i=k ∧ w i ≠ w (i+111)

theorem sign_triples {a b : ZMod 333 → ℤ} (h : IsPair a b) :
    Varies (a+b) ∨ Varies (a-b) := by
  by_cases p : ∀ t, ¬ ConstantOn (a+b) t
  · left
    intro t
    by_contra f
    exact p t (fun i e => by by_contra d; exact f ⟨i,e,d⟩)
  · right
    obtain ⟨t,v⟩ := not_forall.mp p
    have h0 := not_not.mp v
    intro s
    by_contra f
    have u : ConstantOn (a-b) s := fun i e => by by_contra d; exact f ⟨i,e,d⟩
    exact no_two (of_pair h) s t u h0
end
end Legendre.Trip
