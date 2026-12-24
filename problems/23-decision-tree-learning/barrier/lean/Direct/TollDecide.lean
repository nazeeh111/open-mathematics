import Direct.TollPrivate
import Direct.TollLive

/-! When all marked inputs at zero force zero, a single one can still be relevant. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {J : Type} [DecidableEq J] [Fintype J] {q : Fb J}
    {P N Y A : Finset J} {i : J}

def singleOn (A N : Finset J) := ∀ i ∈ A, i ∈ N → ∀ j ∈ A, j ∈ N → j = i

def separate (q : Fb J) (A : Finset J) :=
  (∀ P, positiveTerm q P → singleOn A P) ∧ (∀ N ∈ zeros q, singleOn A N)

omit [Fintype J] in
theorem private_meeting (p : positiveTerm q P) (n : negative q N) :
    ∃ j ∈ P, j ∈ N := by
  by_contra no
  have e : q (bans N) = true := by
    apply p.1
    intro j hj
    have out : j ∉ N := fun u => no ⟨j,hj,u⟩
    simp [bans,out]
  exact Bool.noConfusion (e.symm.trans n.1)

def limited (A Y : Finset J) (x : Input J) :=
  ∀ j, x j = true → j ∈ Y ∨ j ∈ A

theorem single_choice (inc : increasing q) (ok : separate q A)
    (off : q (forces Y ∅) = false) (on : q (forces Y A) = true) :
    ∃ i ∈ A, ∀ x, limited A Y x → q x = true → x i = true ∧
      ∀ z : Input J, z i = true → (∀ j ∉ A, x j = true → z j = true) → q z = true := by
  obtain ⟨N,h⟩ := surviving Y off
  obtain ⟨neg,out⟩ := mem_filter.mp h
  have pick : ∀ P, positiveTerm q P → (∀ j ∈ P, j ∈ Y ∨ j ∈ A) → ∃ i ∈ A, i ∈ N ∧ i ∈ P := by
    intro P p sub
    obtain ⟨i,t,a⟩ := private_meeting p (mem_zeros.mp neg)
    exact ⟨i,(sub i t).resolve_left (out i a),a,t⟩
  obtain ⟨P,hp,s⟩ := find_term inc on
  obtain ⟨i,ia,z,_⟩ := pick P hp (by intro j hj;simpa [forces] using s.1 j hj)
  refine ⟨i,ia,?_⟩
  intro x sm yes
  obtain ⟨Q,a,b⟩ := find_term inc yes
  obtain ⟨t,ta,w,hit⟩ := pick Q a (fun j e => sm j (b.1 _ e))
  have eq := ok.2 N neg i ia z t ta w
  subst t
  refine ⟨b.1 _ hit,?_⟩
  intro u ui other
  apply a.1
  intro j hj
  by_cases inn : j ∈ A
  · exact (ok.1 Q a i ia hit j inn hj).symm ▸ ui
  exact other j inn (b.1 j hj)

theorem choose_projection (inc : increasing q) (ok : separate q A)
    (off : q (forces Y ∅) = false) (on : q (forces Y A) = true) :
    ∃ i ∈ A, ∀ x, limited A Y x → (∀ j ∈ Y, x j = true) → q x = x i := by
  obtain ⟨i,ia,choice⟩ := single_choice inc ok off on
  refine ⟨i,ia,?_⟩
  intro x sm h
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun yes => (choice x sm yes).1,?_⟩
  intro high
  apply (choice (forces Y A) (by intro j hj;simpa [forces] using hj) on).2 _ high
  intro j miss good
  exact h j (by simpa [forces,miss] using good)

end Direct.Toll
