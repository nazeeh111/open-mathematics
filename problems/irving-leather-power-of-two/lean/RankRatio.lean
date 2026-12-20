import WidthRatio
import AntichainBudget

/-!
# The antichain ratio for complete strict preference profiles

The order used here is reverse inclusion on the nontrivial upper
cuts of stable assignments. We construct all line data directly
from the profile, including the permutation at an event.
-/
namespace IrvingLeather.RankHistory
open StableMarriage Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

variable {n : ℕ} (p : Profile n)
abbrev Event := OrderDual ↥(events p)
def cut (e : Event p) : Family n := (OrderDual.ofDual e).val

lemma cut_mem (e : Event p) : cut p e ∈ events p := (OrderDual.ofDual e).property
lemma cut_inj : Function.Injective (cut p) := by
  intro e f he
  apply OrderDual.ofDual.injective
  exact Subtype.ext he

lemma ordered (e f : Event p) : e ≤ f ↔ cut p f ⊆ cut p e := Iff.rfl

def acts (e : Event p) := actors p (cut p e)
def oldSlot (e : Event p) (i : Fin n) :=
  if h : i ∈ acts p e then ((outgoing p (cut_mem p e) i).mp h).choose else i
def newSlot (e : Event p) (i : Fin n) :=
  if h : i ∈ acts p e then ((incoming p (cut_mem p e) i).mp h).choose else i

lemma old_at (e : Event p) {i : Fin n} (h : i ∈ acts p e) :
    departs p (cut p e) i (oldSlot p e i) := by
  rw [oldSlot,dif_pos h]
  exact ((outgoing p (cut_mem p e) i).mp h).choose_spec

lemma new_at (e : Event p) {i : Fin n} (h : i ∈ acts p e) :
    arrives p (cut p e) i (newSlot p e i) := by
  rw [newSlot,dif_pos h]
  exact ((incoming p (cut_mem p e) i).mp h).choose_spec

lemma source_exists (e : Event p) {i : Fin n} (h : i ∈ acts p e) :
    ∃ j, departs p (cut p e) j (newSlot p e i) :=
  (balance p (cut_mem p e) _).mpr ⟨i,new_at p e h⟩

def source (e : Event p) (i : Fin n) :=
  if h : i ∈ acts p e then (source_exists p e h).choose else i

lemma source_old (e : Event p) {i : Fin n} (h : i ∈ acts p e) :
    departs p (cut p e) (source p e i) (newSlot p e i) := by
  rw [source,dif_pos h]
  exact (source_exists p e h).choose_spec

lemma source_act (e : Event p) {i : Fin n} (h : i ∈ acts p e) :
    source p e i ∈ acts p e :=
  (outgoing p (cut_mem p e) _).mpr ⟨_,source_old p e h⟩

lemma source_inj (e : Event p) : Function.Injective (source p e) := by
  intro i j eq
  by_cases hi : i ∈ acts p e
  · have enter := source_act p e hi
    rw [eq] at enter
    have hj : j ∈ acts p e := by
      by_contra h
      simp [source,h] at enter
    have u := source_old p e hi
    rw [eq] at u
    have v := (row_unique p).1 u (source_old p e hj)
    have ai := new_at p e hi
    rw [v] at ai
    exact (col_unique p).2 ai (new_at p e hj)
  · rw [source,dif_neg hi] at eq
    by_cases hj : j ∈ acts p e
    · exact False.elim (hi (eq.symm ▸ source_act p e hj))
    · simpa [source,hj] using eq

def rankWord : WidthLinks.Word (Event p) n where
  lines := acts p
  size := fun e => event_size p (cut_mem p e)
  serial := by
    intro x y i hi hj
    rcases comparable (stable p) (row p i) (mem_filter.mp hi).2 (mem_filter.mp hj).2 with h|h
    · exact Or.inr ((ordered p y x).mpr h)
    · exact Or.inl ((ordered p x y).mpr h)
  oldName := oldSlot p
  newName := newSlot p
  move := fun e => Equiv.ofBijective _ ⟨source_inj p e,Finite.surjective_of_injective (source_inj p e)⟩
  idle := by
    intro e i h
    change source p e i = i
    rw [source,dif_neg h]
  transfer := by
    intro e i h
    exact (row_unique p).1 (old_at p e (source_act p e h)) (source_old p e h)
  distinct := by
    intro x y i hi hj he
    have a := new_at p x hi
    rw [he] at a
    exact cut_inj p (sameArrival p a (new_at p y hj))
  fresh := by
    intro x y i hi hj h he
    have a := old_at p x hi
    rw [he] at a
    exact noReturn p a (new_at p y hj) ((ordered p x y).mp h)
  previous := by
    intro x y i hi hj h
    obtain ⟨B,ha,hb,lo,up,lt⟩ := previousSlot p (old_at p y hj) hi
      (fun f => (not_le_of_gt h) ((ordered p y x).mpr f))
    have mem : B ∈ events p := (event_exists p B).mpr ⟨i,hb⟩
    let z : Event p := OrderDual.toDual ⟨B,mem⟩
    refine ⟨z,hb,(ordered p x z).mpr up,?_,(row_unique p).2 (new_at p z hb) ha⟩
    rcases ((ordered p z y).mpr lo).eq_or_lt with he|le
    · change #(cut p y) < #(cut p z) at lt
      rw [he] at lt
      exact (lt_irrefl _ lt).elim
    exact le

def counts (k : ℕ) := WidthLinks.size (Event p) k

theorem profile_ratio (j : ℕ) :
    4*(j+1)^2 * counts p (j+1) ≤ (n-2*j)*(3*n-4*(j+1))*counts p j :=
  (rankWord p).ratio j

def upperCore (μ : Matching n) := univ.filter fun e => cut p e ∈ core p μ

lemma core_image (μ : Matching n) : (upperCore p μ).image (cut p) = core p μ := by
  ext C
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp he).2
  · intro h
    have h' := (col_iff.mp (core_mem p μ)).1 h
    exact mem_image.mpr ⟨OrderDual.toDual ⟨C,h'⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma candidate (μ : Matching n) :
    WidthLinks.apart (upperCore p μ) := by
  intro e he f hf le
  have h := (col_iff.mp (core_mem p μ)).2
  exact cut_inj p (h _ (mem_filter.mp hf).2 _ (mem_filter.mp he).2
    ((ordered p e f).mp le)).symm

theorem stable_upper : numStableMatchings p ≤ ∑ j ∈ range (n/2+1), counts p j := by
  let C := (univ : Finset (Finset (Event p))).filter WidthLinks.apart
  have bound (A) (h : A ∈ C) : #A ∈ range (n/2+1) := by
    have z := (rankWord p).apart_count (mem_filter.mp h).2
    have w := (A.biUnion (rankWord p).lines).card_le_univ
    rw [Fintype.card_fin] at w
    exact mem_range.mpr (by omega)
  have level_eq (j : ℕ) : counts p j = ∑ _ ∈ C.filter (fun A => #A = j), (1 : ℕ) := by
    simp [counts,WidthLinks.size,WidthLinks.level,C,filter_filter]
  simp_rw [level_eq]
  rw [sum_fiberwise_of_maps_to (g:=card) (s:=C) bound]
  have eq : numStableMatchings p = #(stable p) := by
    simp [numStableMatchings,stable,Fintype.card_subtype]
  rw [eq]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  refine card_le_card_of_injOn (upperCore p) ?_ ?_
  · exact fun μ _ => mem_filter.mpr ⟨mem_univ _,candidate p μ⟩
  · intro μ hm ν hn he
    apply core_inj p hm hn
    rw [← core_image p μ,← core_image p ν,he]

#print axioms rankWord
#print axioms profile_ratio
#print axioms stable_upper
end
end IrvingLeather.RankHistory
