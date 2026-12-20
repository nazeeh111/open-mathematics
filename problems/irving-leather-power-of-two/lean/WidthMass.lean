import MarkedGrid
import WidthLinks
import Mathlib.Tactic.Choose

/-!
# The support budget of a realized subhistory

We mark two actual new partnerships at each exchange. The calendar may
contain idle ticks, so a subhistory can keep the original time stamps.
-/
namespace IrvingLeather.WidthLinks
open Finset IrvingLeather.Meeting IrvingLeather.Prefix IrvingLeather.Prefix.Selected
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {α : Type} [PartialOrder α] {n : ℕ}
variable (wires : α → Finset (Fin n))
variable (X : Finset α)

def area (e : α) := (X.filter (fun f => f ≤ e)).biUnion wires

lemma actor_area {e : α} (ex : e ∈ X) : wires e ⊆ area wires X e :=
  fun _ h => mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨ex,le_rfl⟩,h⟩

lemma nesting {e f : α} (h : e ≤ f) : area wires X e ⊆ area wires X f := by
  intro i hi
  obtain ⟨z,hz,zi⟩ := mem_biUnion.mp hi
  obtain ⟨zx,ze⟩ := mem_filter.mp hz
  exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨zx,ze.trans h⟩,zi⟩

lemma area_active (e : α) : area wires X e ⊆ X.biUnion wires := by
  intro i hi
  obtain ⟨z,hz,zi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨z,(mem_filter.mp hz).1,zi⟩

variable (τ : α → ℕ) (π : ℕ → Equiv.Perm (Fin n))
variable (serial : ∀ x y i, i ∈ wires x → i ∈ wires y → x ≤ y ∨ y ≤ x)
variable (order : StrictMono τ) (inj : Function.Injective τ)
variable (exactMoves : ∀ t i, i ∈ movers π t ↔ ∃ x ∈ X, τ x = t ∧ i ∈ wires x)

include serial order inj exactMoves in
lemma cone {e : α} {i : Fin n} (ex : e ∈ X) (act : i ∈ wires e)
    (t : ℕ) (ht : t ≤ τ e + 1) : Meeting.past π t i ⊆ area wires X e := by
  induction t generalizing e i with
  | zero =>
    rw [Meeting.past]
    exact singleton_subset_iff.mpr (actor_area wires X ex act)
  | succ t ih =>
    rw [Meeting.past]
    split
    · rename_i h
      obtain ⟨z,zx,eq,zi⟩ := (exactMoves t i).mp h
      have ze : z ≤ e := by
        rcases serial z e i zi act with k | k
        · exact k
        rcases k.eq_or_lt with k | k
        · exact k.ge
        · have a := order k
          omega
      intro j hj
      obtain ⟨l,ml,lj⟩ := mem_biUnion.mp hj
      obtain ⟨v,vx,r,vl⟩ := (exactMoves t l).mp ml
      have same : v = z := inj (r.trans eq.symm)
      subst v
      exact nesting wires X ze (ih zx vl (by omega) lj)
    · exact ih ex act (by omega)

def issue (x : α) (i : Fin n) := (i,π (τ x + 1) i)

variable (T : ℕ) (finish : ∀ x ∈ X, τ x < T)
variable (init : π 0 = Equiv.refl (Fin n))
variable (noReturn : ∀ x ∈ X, ∀ i ∈ wires x, ∀ t ≤ τ x, π t i ≠ π (τ x + 1) i)

omit [PartialOrder α] in
include noReturn finish in
lemma new_time {x : α} {i : Fin n} (hx : x ∈ X) (hi : i ∈ wires x) :
    arrival π T i (π (τ x + 1) i) = τ x + 1 := by
  have h : arrival π T i (π (τ x + 1) i) ≤ τ x + 1 := by
    unfold arrival
    apply Nat.find_min'
    exact Or.inl rfl
  refine Nat.le_antisymm h ?_
  have eq := arrives π T (h.trans (finish x hx))
  exact Nat.lt_of_not_ge (fun he => noReturn x hx i hi _ he eq)

include order inj serial exactMoves noReturn finish init in
theorem calendar_mass (N : ℕ) (cap : #(X.biUnion wires) ≤ N)
    (two : ∀ x ∈ X, 2 ≤ #(wires x)) :
    4*#X*(#X+N) ≤ 3*N*(∑ e ∈ X, #(area wires X e)) := by
  have pick (x : α) : ∃ U : Finset (Fin n), x ∈ X → U ⊆ wires x ∧ #U = 2 := by
    by_cases h : x ∈ X
    · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (two x h)
      exact ⟨{i,j}, fun _ => ⟨insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩, by simp [ne]⟩⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose U step using pick
  let R (x : α) := (U x).image (issue τ π x)
  let V := X.biUnion R
  have pair (x : α) (hx : x ∈ X) : #(R x) = 2 := by
    have f : Function.Injective (issue τ π x) := fun _ _ h => congrArg Prod.fst h
    exact (card_image_of_injective _ f).trans (step x hx).2
  have earlier (x : α) (hx : x ∈ X) (p : Fin n × Fin n) (hp : p ∈ R x) :
      arrival π T p.1 p.2 = τ x + 1 ∧ p.1 ∈ wires x ∧ p.2 = π (τ x + 1) p.1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have f := (step x hx).1 hi
    exact ⟨new_time wires X τ π T finish noReturn hx f,f,rfl⟩
  have sep : Set.PairwiseDisjoint (X : Set α) R := by
    intro x hx y hy ne
    refine disjoint_left.mpr ?_
    intro p hp hq
    have e := (earlier x hx p hp).1.symm.trans (earlier y hy p hq).1
    exact ne (inj (Nat.succ.inj e))
  have contain (x : α) (hx : x ∈ X) (p : Fin n × Fin n) (hp : p ∈ R x) :
      scope π T p.1 p.2 ⊆ area wires X x := by
    obtain ⟨e,i,_⟩ := earlier x hx p hp
    unfold scope
    rw [e]
    exact cone wires X τ π serial order inj exactMoves hx i _ le_rfl
  refine active_mass π T init V ?_ ?_ (X.biUnion wires) #X _ N ?_ cap ?_ ?_
  · intro p hp
    obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨_,i,eq⟩ := earlier x hx p hp'
    have u := noReturn x hx _ i 0 (Nat.zero_le _)
    rw [init,Equiv.refl_apply,← eq] at u
    exact u
  · intro p hp
    obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp hp
    rw [(earlier x hx p hp').1]
    exact finish x hx
  · intro p hp
    obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨e,i,eq⟩ := earlier x hx p hp'
    refine ⟨mem_biUnion.mpr ⟨x,hx,i⟩,area_active wires X x (contain x hx p hp' ?_)⟩
    unfold scope
    rw [e,eq]
    exact partner_mem π init _ _
  · unfold V
    rw [card_biUnion sep,sum_congr rfl pair]
    simp [mul_comm]
  · unfold totalSupport V
    rw [sum_biUnion sep,mul_sum]
    refine sum_le_sum ?_
    intro x hx
    have k : (∑ _p ∈ R x, #(area wires X x)) = 2*#(area wires X x) := by
      simp [pair x hx]
    rw [← k]
    exact sum_le_sum (fun p hp => card_le_card (contain x hx p hp))

#print axioms calendar_mass
end
end IrvingLeather.WidthLinks
