import Direct.OverlapEdit
import Direct.OverlapLearn

/-! Standalone statement using an arbitrary truth function of the
indices of the satisfied terms. No representation data reach Q. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
namespace CheckOverlap

abbrev Coins (n d : ℕ) :=
  Fin (2^d * (2*Fintype.card (Fin n) + Fintype.card (Fin n)*d + 2)) → Input (Fin n)

theorem coin_count (n d : ℕ) :
    Fintype.card (Coins n d) = 2^(n * (2^d * (2*n+n*d+2))) := by
  simp only [Coins,Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]

def Goal (n w t : ℕ) : Prop :=
  let d := t*w
  let k := w/2
  let B := min (t*w*w) (t*(w-k)*(k+1)^(k+1)/k^k)
  ∃ Q : Coins n d → Program (Fin n) (UniformBarrier.Tree (Fin n)),
    (∀ z, (Q z).cost ≤
      (2^d * (n * ((2^d * (2*n+n*d+2))*2)) + 1) * 2^(2*B)) ∧
    (∀ z f, height ((Q z).run f) ≤ B ∧ ((Q z).run f).leaves ≤ 2^B) ∧
    ∀ (f : Input (Fin n) → Bool) (m : ℕ)
      (S : Fin m → Finset (Fin n)) (y : Fin m → Input (Fin n)) (H : Finset (Fin m) → Bool),
      let A := fun x : Input (Fin n) => univ.filter fun j => ∀ i ∈ S j, x i = y j i
      (∀ j, (S j).card ≤ w) → (∀ x, (A x).card ≤ t) → (∀ x, f x = H (A x)) →
      3 * Fintype.card (Coins n d) ≤
        4 * (univ.filter fun z : Coins n d => ∀ x, ((Q z).run f).run x = f x).card

theorem accepted (n w t : ℕ) (p : 0 < w) : Goal n w t := by
  obtain ⟨Q,cost,size,good⟩ := Direct.Overlap.learn_hidden (Fin n) w t p
  refine ⟨Q,?_,size,?_⟩
  · simpa only [Direct.Overlap.expense,Direct.Overlap.ceiling,Direct.Overlap.sharpBudget,
      probe,trials,Fintype.card_fin] using cost
  intro f m S y H A width cap out
  apply good f (Fin m) S y univ
  have same (x : Input (Fin n)) : Direct.Overlap.active S y univ x = A x := by
    ext j
    simp [A,Direct.Overlap.active,truth,Agrees]
  refine ⟨fun j _ => width j,?_,H,?_⟩
  · intro x
    rw [same]
    exact cap x
  intro x
  rw [same]
  exact out x

/-- No bound is assumed on the number of forcing patterns or on the
number of overlapping rules. F denotes the true positives and U
the region predicted zero. -/
theorem edited (n v : ℕ) (U F B : Finset (Input (Fin n))) :
    (univ.filter fun x : Input (Fin n) => ∃ S : Finset (Fin n),
      (∀ z : Input (Fin n), (∀ i ∈ S, z i = x i) → z ∈ U) ∧
      ∃ (T : Finset (Fin n)) (y : Input (Fin n)),
        T.card ≤ v ∧ Disjoint S T ∧
        ∀ z : Input (Fin n), (∀ i ∈ T, z i = y i) → z ∈ F ∨ z ∈ B).card ≤
      ((U ∩ F) ∪ B).card * 2^v := by
  have h : (univ.filter fun x : Input (Fin n) => ∃ S : Finset (Fin n),
      (∀ z : Input (Fin n), (∀ i ∈ S, z i = x i) → z ∈ U) ∧
      ∃ (T : Finset (Fin n)) (y : Input (Fin n)),
        T.card ≤ v ∧ Disjoint S T ∧
        ∀ z : Input (Fin n), (∀ i ∈ T, z i = y i) → z ∈ F ∨ z ∈ B)
        = univ.filter (Direct.Overlap.admissible U (F ∪ B) v) := by
    ext x
    simp only [mem_filter,Direct.Overlap.admissible,Agrees,mem_union]
  rw [h]
  exact Direct.Overlap.ambient U F B v

#print axioms edited
#print axioms Direct.Overlap.ambient_tight

#print axioms accepted
#print axioms Direct.Overlap.learn_hidden
#print axioms Direct.Overlap.Model.realize
#print axioms Direct.Overlap.Model.blocks
#print axioms Direct.Overlap.count_solo
#print axioms Direct.Overlap.geometric_rate
#print axioms Direct.Overlap.Model.optimized
#print axioms Direct.Overlap.History.more
#print axioms Direct.Overlap.reads_build
#print axioms Direct.Overlap.success

end CheckOverlap
