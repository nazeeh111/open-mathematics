import WidthMass
import Mathlib.Data.Finset.Max

/-!
# Replaying a convex selection of exchanges

Each line has named arrivals and departures, and each event permutes the
departing partners of its participants. This file constructs a calendar
on the starting labels of any convex block and proves no returns there.
-/
namespace IrvingLeather.WidthLinks
open Finset IrvingLeather.Meeting
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {α : Type} [PartialOrder α] {n : ℕ}

/-- Local data of an exchange order. Poset comparisons may include
precedences in addition to those imposed by the common lines. -/
structure Word (α : Type) [PartialOrder α] (n : ℕ) where
  lines : α → Finset (Fin n)
  size : ∀ x, 2 ≤ #(lines x)
  serial : ∀ x y i, i ∈ lines x → i ∈ lines y → x ≤ y ∨ y ≤ x
  oldName : α → Fin n → Fin n
  newName : α → Fin n → Fin n
  move : α → Equiv.Perm (Fin n)
  idle : ∀ x i, i ∉ lines x → move x i = i
  transfer : ∀ x i, i ∈ lines x → oldName x (move x i) = newName x i
  distinct : ∀ x y i, i ∈ lines x → i ∈ lines y → newName x i = newName y i → x = y
  fresh : ∀ x y i, i ∈ lines x → i ∈ lines y → x ≤ y → oldName x i ≠ newName y i
  previous : ∀ x y i, i ∈ lines x → i ∈ lines y → x < y →
    ∃ z, i ∈ lines z ∧ x ≤ z ∧ z < y ∧ newName z i = oldName y i

namespace Word
variable (H : Word α n) (X : Finset α)
variable (τ : α → ℕ) (order : StrictMono τ) (inj : Function.Injective τ)

def contiguous (H : Word α n) (X : Finset α) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z i, i ∈ H.lines x → i ∈ H.lines y → i ∈ H.lines z →
    x ≤ z → z ≤ y → z ∈ X

def turn (t : ℕ) : Equiv.Perm (Fin n) :=
  if h : ∃ x ∈ X, τ x = t then H.move h.choose else Equiv.refl _

def replay : ℕ → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | t+1 => (H.turn X τ t).trans (replay t)

include inj in
lemma execute {x : α} (hx : x ∈ X) (i : Fin n) :
    H.replay X τ (τ x+1) i = H.replay X τ (τ x) (H.move x i) := by
  have h : ∃ y ∈ X, τ y = τ x := ⟨x,hx,rfl⟩
  rw [replay,Equiv.trans_apply,turn,dif_pos h,inj h.choose_spec.2]

lemma legal {x : α} {i : Fin n} (hi : i ∈ H.lines x) : H.move x i ∈ H.lines x := by
  by_contra h
  have e := (H.move x).injective (H.idle x _ h)
  exact h (by rw [e]; exact hi)

lemma forced {x : α} {i : Fin n} (hi : i ∈ H.lines x) : H.move x i ≠ i := by
  intro e
  have r := H.transfer x i hi
  rw [e] at r
  exact H.fresh x x i hi hi le_rfl r

include inj in
lemma participants (t : ℕ) (i : Fin n) :
    i ∈ movers (H.replay X τ) t ↔ ∃ x ∈ X, τ x = t ∧ i ∈ H.lines x := by
  simp only [movers,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    rw [replay,Equiv.trans_apply,turn] at h
    split at h
    · rename_i ex
      obtain ⟨hx,eq⟩ := ex.choose_spec
      refine ⟨ex.choose,hx,eq,?_⟩
      exact Classical.byContradiction (fun no => h (congrArg _ (H.idle _ _ no)))
    · exact False.elim (h rfl)
  · rintro ⟨x,hx,rfl,i'⟩ h
    rw [H.execute X τ inj hx i] at h
    exact H.forced i' ((H.replay X τ (τ x)).injective h)

include inj in
lemma still (i : Fin n) {s t : ℕ} (le : s ≤ t)
    (none : ∀ x ∈ X, i ∈ H.lines x → s ≤ τ x → τ x < t → False) :
    H.replay X τ s i = H.replay X τ t i := by
  induction le with
  | refl => rfl
  | @step t ht ih =>
    have prev := ih (fun x hx a l r => none x hx a l (r.trans (Nat.lt_succ_self _)))
    refine prev.trans (Eq.symm ?_)
    by_contra ne
    have m : i ∈ movers (H.replay X τ) t := mem_filter.mpr ⟨mem_univ _,ne⟩
    obtain ⟨x,hx,e,a⟩ := (H.participants X τ inj t i).mp m
    exact none x hx a (e.symm ▸ ht) (by omega)

include order in
lemma earlier {x y : α} {i : Fin n} (hi : i ∈ H.lines x) (hj : i ∈ H.lines y)
    (lt : τ x < τ y) : x < y := by
  rcases H.serial x y i hi hj with h | h
  · rcases h.eq_or_lt with eq | le
    · exact False.elim ((ne_of_lt lt) (congrArg τ eq))
    · exact le
  · exact False.elim (not_le_of_gt lt (order.monotone h))

def first (x : α) (i : Fin n) :=
  x ∈ X ∧ i ∈ H.lines x ∧ ∀ z ∈ X, i ∈ H.lines z → τ x ≤ τ z

def label (i : Fin n) :=
  if h : ∃ x, H.first X τ x i then H.oldName h.choose i else i

include inj in
lemma first_label {x : α} {i : Fin n} (h : H.first X τ x i) :
    H.label X τ i = H.oldName x i := by
  have ex : ∃ y, H.first X τ y i := ⟨x,h⟩
  obtain ⟨hx,hi,l⟩ := ex.choose_spec
  have eq := inj ((l _ h.1 h.2.1).antisymm (h.2.2 _ hx hi))
  rw [label,dif_pos ex,eq]

/- Either the original label is still present or there is a last move. -/
include inj in
lemma recent (i : Fin n) (s : ℕ) :
    (H.replay X τ s i = i ∧ ∀ x ∈ X, i ∈ H.lines x → s ≤ τ x) ∨
      ∃ x ∈ X, i ∈ H.lines x ∧ τ x < s ∧
        H.replay X τ s i = H.replay X τ (τ x+1) i ∧
        ∀ z ∈ X, i ∈ H.lines z → τ z < s → τ z ≤ τ x := by
  let U := X.filter (fun x => i ∈ H.lines x ∧ τ x < s)
  by_cases u : U.Nonempty
  · obtain ⟨x,hx,top⟩ := exists_max_image U τ u
    obtain ⟨h,hi,hs⟩ := mem_filter.mp hx
    have last : ∀ z ∈ X, i ∈ H.lines z → τ z < s → τ z ≤ τ x :=
      fun z hz zi zs => top _ (mem_filter.mpr ⟨hz,zi,zs⟩)
    exact Or.inr ⟨x,h,hi,hs,(H.still X τ inj i hs
      (fun z hz zi zl zs => not_lt_of_ge (last z hz zi zs) zl)).symm,last⟩
  · have f : ∀ x ∈ X, i ∈ H.lines x → s ≤ τ x := by
      intro x hx hi
      exact le_of_not_gt (fun lt => u ⟨x,mem_filter.mpr ⟨hx,hi,lt⟩⟩)
    have e := H.still X τ inj i (Nat.zero_le s)
      (fun x hx hi _ ht => not_le_of_gt ht (f x hx hi))
    exact Or.inl ⟨e.symm,f⟩


variable (cv : H.contiguous X)
include order inj cv in
lemma actual {x : α} (hx : x ∈ X) {i : Fin n} (hi : i ∈ H.lines x) :
    H.label X τ (H.replay X τ (τ x + 1) i) = H.newName x i := by
  generalize ht : τ x = t
  induction t using Nat.strong_induction_on generalizing x i with
  | h t ih =>
    subst t
    rw [H.execute X τ inj hx i, ← H.transfer _ _ hi]
    have act := H.legal hi
    rcases H.recent X τ inj _ (τ x) with ⟨e,f⟩ | ⟨z,hz,zi,lt,e,last⟩
    · rw [e]
      exact H.first_label X τ inj ⟨hx,act,f⟩
    · have zx := H.earlier τ order zi act lt
      obtain ⟨r,ri,zr,rx,matchNames⟩ := H.previous _ _ _ zi act zx
      have hr := cv z hz x hx r _ zi act ri zr rx.le
      have eq := inj ((order.monotone zr).antisymm (last r hr ri (order rx)))
      subst r
      rw [e]
      exact (ih _ lt hz zi rfl).trans matchNames

include order inj cv in
lemma unused (x : α) (hx : x ∈ X) (i : Fin n) (hi : i ∈ H.lines x)
    (t : ℕ) (ht : t ≤ τ x) :
    H.replay X τ t i ≠ H.replay X τ (τ x+1) i := by
  intro h
  have new := H.actual X τ order inj cv hx hi
  rw [← h] at new
  rcases H.recent X τ inj i t with ⟨e,f⟩ | ⟨z,hz,zi,zl,e,_⟩
  · rw [e] at new
    obtain ⟨y,hy,lo⟩ := exists_min_image (X.filter fun z => i ∈ H.lines z) τ
      ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩
    obtain ⟨yx,yi⟩ := mem_filter.mp hy
    have firstY : H.first X τ y i :=
      ⟨yx,yi,fun z hz k => lo z (mem_filter.mpr ⟨hz,k⟩)⟩
    have yxle : y ≤ x := by
      rcases (firstY.2.2 x hx hi).eq_or_lt with k | k
      · exact (inj k).le
      exact (H.earlier τ order yi hi k).le
    rw [H.first_label X τ inj firstY] at new
    exact H.fresh y x i yi hi yxle new
  · rw [e,H.actual X τ order inj cv hz zi] at new
    have ne : z ≠ x := fun he => (zl.trans_le ht).ne (congrArg τ he)
    exact ne (H.distinct _ _ _ zi hi new)

include order inj cv in
theorem support_sum (N : ℕ) (cap : #(X.biUnion H.lines) ≤ N) :
    4*#X*(#X+N) ≤ 3*N*(∑ e ∈ X, #(area H.lines X e)) := by
  exact calendar_mass H.lines X τ (H.replay X τ) H.serial order inj
    (H.participants X τ inj) (X.sup τ + 1)
    (fun x hx => Nat.lt_succ_of_le (le_sup hx)) rfl (H.unused X τ order inj cv)
    N cap (fun x _ => H.size x)


#print axioms actual
#print axioms unused
#print axioms support_sum
end Word
end
end IrvingLeather.WidthLinks
