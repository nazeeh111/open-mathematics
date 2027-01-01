import PhaseWords
import Mathlib.Tactic.Ring

/-! Local statements for the two-filling height verifier. The hypotheses
describe the two lists of contacts and the actual gaps between continuing
tiles. No planar realization or SAT existence is assumed by these lemmas. -/
namespace PalletLoading.Spare

/-- Every full column has exactly one surplus packet. -/
theorem two_fillings {a b u v i j : ℕ} (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (hu : u < b) (hv : v < a)
    (height : a*i + b*j = a*b + a*u + b*v) :
    (i = u+b ∧ j = v) ∨ (i = u ∧ j = v+a) := by
  have hi : i % b = u := by
    rw [← Nat.mod_eq_of_lt hu]
    apply countsCongruentOfSameHeight cop.symm (i := i) (j := u) (u := j) (v := a+v)
    rw [height]
    ring
  have hj : j % a = v := by
    rw [← Nat.mod_eq_of_lt hv]
    apply countsCongruentOfSameHeight cop (i := j) (j := v) (u := i) (v := b+u)
    calc
      _ = a*i + b*j := by ring
      _ = _ := by rw [height]; ring
  have iu : u+b*(i/b) = i := by simpa only [hi] using Nat.mod_add_div i b
  have jv : v+a*(j/a) = j := by simpa only [hj] using Nat.mod_add_div j a
  have eq : a*b * (i/b + j/a) + (a*u + b*v) = a*b * 1 + (a*u+b*v) := by
    calc
      _ = a*(u+b*(i/b))+b*(v+a*(j/a)) := by ring
      _ = _ := by rw [iu, jv, height]; ring
  have rem := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pa pb) (Nat.add_right_cancel eq)
  have split : ∀ x y : ℕ, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    intro x y ex
    omega
  rcases split _ _ rem with h | h
  · rw [h.1] at iu
    rw [h.2] at jv
    simp at iu jv
    exact Or.inl ⟨iu.symm,jv.symm⟩
  · rw [h.1] at iu
    rw [h.2] at jv
    simp at iu jv
    exact Or.inr ⟨iu.symm,jv.symm⟩

/-- Equating threshold literals up to one past the last possible count
is equivalent to matching the counts with the given signed offset. -/
theorem threshold_iff {s t m : ℕ} (bnd : s ≤ m) (offset : ℤ) :
    (∀ k : ℕ, k ≤ m+1 → (k ≤ s ↔ (k : ℤ) + offset ≤ (t:ℤ))) ↔
     (t:ℤ) = (s:ℤ) + offset := by
  constructor
  · intro h
    have lo := (h s (by omega)).mp (Nat.le_refl _)
    have hi := (h (s+1) (by omega)).not.mp (by omega)
    omega
  · intro eq k _
    omega

/-- This is the vertical-coordinate check on a continuing tile of height a.
The variables h and h' count earlier vacancies on its two faces. -/
theorem ordinate_iff {a b i j h h' s t m : ℕ} (bnd : s ≤ m) :
    a*i + b*s + h = a*j + b*t + h' ↔
    ∃ delta : ℤ, (b:ℤ)*delta = (a:ℤ)*((i:ℤ)-j) + h - h' ∧
      ∀ k : ℕ, k ≤ m+1 → (k ≤ s ↔ (k:ℤ) + delta ≤ (t:ℤ)) := by
  have nat_eq : a*i + b*s + h = a*j + b*t + h' ↔
      (b:ℤ)*((t:ℤ)-s) = (a:ℤ)*((i:ℤ)-j) + h - h' := by
    rw [mul_sub,mul_sub]
    rw [← Int.ofNat_mul,← Int.ofNat_mul,← Int.ofNat_mul,← Int.ofNat_mul]
    omega
  rw [nat_eq]
  constructor
  · intro eq
    exact ⟨(t:ℤ)-s,eq,(threshold_iff bnd _).mpr (by omega)⟩
  · rintro ⟨delta,eq,hs⟩
    have h' := (threshold_iff bnd _).mp hs
    rw [show (t:ℤ)-s = delta by omega,eq]

/-! The change count in one projection. Each bin is a list of gaps,
partitioned by the contacts which continue in this projection. The other
orientation can put more than one physical gap in one bin. -/

def total {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => f x + total f xs

structure Gap where
  old : ℕ
  new : ℕ
  oldOther : ℕ
  newOther : ℕ
  oldHoles : ℕ
  newHoles : ℕ

def Gap.incident (g : Gap) := g.oldHoles + g.newHoles
def Gap.level (a b : ℕ) (g : Gap) := a*g.old + b*g.oldOther + g.oldHoles
def Gap.balanced (a b : ℕ) (g : Gap) : Prop :=
  Gap.level a b g = a*g.new + b*g.newOther + g.newHoles

def changed (xs : List Gap) : ℕ :=
  if total Gap.old xs = total Gap.new xs then 0 else 1

private theorem full_period {a b : ℕ}
    (cop : a.Coprime b) (g : Gap) (fit : Gap.balanced a b g)
    (empty : g.incident = 0) (diff : g.old ≠ g.new) : a*b ≤ Gap.level a b g := by
  unfold Gap.incident at empty
  have old : g.oldHoles = 0 := by omega
  have new : g.newHoles = 0 := by omega
  unfold Gap.balanced Gap.level at fit
  simp only [old,new,Nat.add_zero] at fit
  have same := countsCongruentOfSameHeight cop.symm fit
  unfold Gap.level
  by_cases large : b ≤ g.old
  · exact (Nat.mul_le_mul_left a large).trans (by omega)
  by_cases large' : b ≤ g.new
  · have h := Nat.mul_le_mul_left a large'
    omega
  rw [Nat.mod_eq_of_lt (by omega : g.old < b),
      Nat.mod_eq_of_lt (by omega : g.new < b)] at same
  exact (diff same).elim

private theorem bin_bound {a b : ℕ} (cop : a.Coprime b)
    (xs : List Gap) (ok : ∀ g ∈ xs, Gap.balanced a b g)
    (diff : total Gap.old xs ≠ total Gap.new xs) :
    a*b ≤ total (Gap.level a b) xs + a*b * total Gap.incident xs := by
  induction xs with
  | nil => exact (diff rfl).elim
  | cons g gs ih =>
    have first := ok g (by simp)
    have tail : ∀ h ∈ gs, Gap.balanced a b h := by
      intro h mem
      exact ok h (List.mem_cons_of_mem _ mem)
    simp only [total, Nat.mul_add] at diff ⊢
    by_cases h : g.old = g.new
    · have paid := ih tail (by omega)
      omega
    by_cases z : g.incident = 0
    · have paid := full_period cop g first z h
      omega
    · have paid : a*b*1 ≤ a*b*g.incident := Nat.mul_le_mul_left _ (by omega)
      omega

private theorem weighted {a b : ℕ} (cop : a.Coprime b)
    (bins : List (List Gap)) (ok : ∀ xs ∈ bins, ∀ g ∈ xs, Gap.balanced a b g) :
    a*b*total changed bins ≤
      total (total (Gap.level a b)) bins + a*b*total (total Gap.incident) bins := by
  induction bins with
  | nil => simp [total]
  | cons xs xss ih =>
    have first := ok xs (by simp)
    have rest := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    simp only [total, Nat.mul_add]
    by_cases same : total Gap.old xs = total Gap.new xs
    · rw [show changed xs = 0 from if_pos same]
      omega
    · have paid := bin_bound cop xs first same
      rw [show changed xs = 1 from if_neg same]
      omega

/-- The number of changed bins is at most the total incidences plus
the number of periods in the height. -/
theorem charged_bins {a b H : ℕ} (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (bins : List (List Gap)) (ok : ∀ xs ∈ bins, ∀ g ∈ xs, Gap.balanced a b g)
    (height : total (total (Gap.level a b)) bins ≤ H) :
    total changed bins ≤ total (total Gap.incident) bins + H/(a*b) := by
  have sum := weighted cop bins ok
  have h : total changed bins - total (total Gap.incident) bins ≤ H/(a*b) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos pa pb),Nat.mul_comm _ (a*b),
        Nat.mul_sub_left_distrib]
    omega
  omega

/-- A full gap cannot increase its A count when the incoming B count is below a.
If it changes, it must spend at least b incoming A contacts. -/
theorem gap_direction {a b : ℕ} (pa : 0 < a) (cop : a.Coprime b)
    (g : Gap) (fit : Gap.balanced a b g) (empty : g.incident = 0)
    (small : g.oldOther < a) (diff : g.old ≠ g.new) :
    b ≤ g.old ∧ g.new < g.old := by
  unfold Gap.incident at empty
  unfold Gap.balanced Gap.level at fit
  rw [show g.oldHoles = 0 by omega,show g.newHoles = 0 by omega] at fit
  simp only [Nat.add_zero] at fit
  have lower : g.new < g.old := by
    by_contra e
    have inc := Nat.mul_le_mul_left a (show g.old ≤ g.new by omega)
    have pb : 0 < b := by
      by_contra e
      have az : b = 0 := by omega
      rw [az] at fit
      simp only [Nat.zero_mul,Nat.add_zero] at fit
      exact diff (Nat.eq_of_mul_eq_mul_left pa fit)
    have dec : g.newOther ≤ g.oldOther :=
      Nat.le_of_mul_le_mul_left (by omega : b*g.newOther ≤ b*g.oldOther) pb
    have mod := countsCongruentOfSameHeight cop
      (show b*g.oldOther + a*g.old = b*g.newOther + a*g.new by omega)
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (lt_of_le_of_lt dec small)] at mod
    rw [mod] at fit
    exact diff (Nat.eq_of_mul_eq_mul_left pa (Nat.add_right_cancel fit))
  refine ⟨?_,lower⟩
  by_contra e
  have mod := countsCongruentOfSameHeight cop.symm fit
  rw [Nat.mod_eq_of_lt (by omega : g.old < b),
      Nat.mod_eq_of_lt (by omega : g.new < b)] at mod
  exact diff mod

def transfers (g : Gap) : ℕ := if g.old = g.new then 0 else 1

private theorem pays {a b : ℕ} (pa : 0 < a) (cop : a.Coprime b)
    (xs : List Gap) (valid : ∀ g ∈ xs, Gap.balanced a b g ∧ g.incident = 0)
    (small : total Gap.oldOther xs < a) :
    b*total transfers xs ≤ total Gap.old xs := by
  induction xs with
  | nil => simp [total]
  | cons g gs ih =>
    have fit := valid g (by simp)
    simp only [total] at small
    have tail := ih (fun h mem => valid h (List.mem_cons_of_mem _ mem)) (by omega)
    have front : b * transfers g ≤ g.old := by
      unfold transfers
      split
      · simp
      · rename_i diff
        rw [Nat.mul_one]
        exact (gap_direction pa cop g fit.1 fit.2 (by omega) diff).1
    simp only [total,Nat.mul_add]
    exact Nat.add_le_add front tail

/-- Given the full gaps on the face with fewer than a B letters,
there is at most one transfer across the cut. -/
theorem single_transfer {a b : ℕ} (pa : 0 < a) (cop : a.Coprime b)
    (xs : List Gap) (valid : ∀ g ∈ xs, Gap.balanced a b g ∧ g.incident = 0)
    (small : total Gap.oldOther xs < a) (less : total Gap.old xs < 2*b) :
    total transfers xs ≤ 1 := by
  have charge := pays pa cop xs valid small
  by_contra fail
  have needed := Nat.mul_le_mul_left b (by omega : 2 ≤ total transfers xs)
  omega

/-- Two candidate erasures in a word shorter than two whole packets
lead to the same ordered list. Extend the finite word arbitrarily beyond
its end. No condition on the extension is used. -/
def eraseAt {α : Type} (w : ℕ → α) (p r : ℕ) (i : ℕ) := w (if i < r then i else i+p)

private theorem erase_ordered {α : Type} (w : ℕ → α) {n p r s : ℕ}
    (short : n < 2*p) (order : r ≤ s) (fits : s+p ≤ n)
    (left : ∀ i, r ≤ i → i < r+p → w i = w r)
    (right : ∀ i, s ≤ i → i < s+p → w i = w s) :
    eraseAt w p r = eraseAt w p s := by
  funext i
  unfold eraseAt
  by_cases low : i < r
  · rw [if_pos low, if_pos (lt_of_lt_of_le low order)]
  by_cases high : i < s
  · rw [if_neg low,if_pos high]
    exact ((right (i+p) (by omega) (by omega)).trans
      (left s order (by omega))).trans (left i (by omega) (by omega)).symm
  rw [if_neg low, if_neg high]

theorem packet_unique {α : Type} (w : ℕ → α) {n p r s : ℕ}
    (short : n < 2*p) (fit₁ : r+p ≤ n) (fit₂ : s+p ≤ n)
    (left : ∀ i, r ≤ i → i < r+p → w i = w r)
    (right : ∀ i, s ≤ i → i < s+p → w i = w s) :
    eraseAt w p r = eraseAt w p s := by
  rcases Nat.le_total r s with ord | ord
  · exact erase_ordered w short ord fit₂ left right
  · exact (erase_ordered w short ord fit₁ right left).symm

/-- Counts for a cut incident with a vacancy. -/
structure Cut where
  incidence : ℕ
  binsA : List (List Gap)
  binsB : List (List Gap)

def legal (a b H c : ℕ) (bins : List (List Gap)) : Prop :=
  (∀ xs ∈ bins, ∀ g ∈ xs, Gap.balanced a b g) ∧
  total (total (Gap.level a b)) bins ≤ H ∧
  total (total Gap.incident) bins ≤ c

def Cut.valid (a b H : ℕ) (g : Cut) :=
  legal a b H g.incidence g.binsA ∧ legal b a H g.incidence g.binsB

def Cut.fields (g : Cut) := 2 + 2*(total changed g.binsA + total changed g.binsB)

private theorem per_cut {a b H : ℕ} (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (q : H/(a*b) ≤ 2) (c : Cut) (h : c.valid a b H) :
    c.fields ≤ 10+4*c.incidence := by
  have x := charged_bins pa pb cop c.binsA h.1.1 h.1.2.1
  have y := charged_bins pb pa cop.symm c.binsB h.2.1 h.2.2.1
  rw [Nat.mul_comm b a] at y
  have ca := h.1.2.2
  have cb := h.2.2.2
  unfold Cut.fields
  omega

theorem total_fields {a b H K : ℕ} (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (q : H/(a*b) ≤ 2) (cs : List Cut) (valid : ∀ c ∈ cs, c.valid a b H)
    (length : cs.length ≤ 2*K) (vacancies : total Cut.incidence cs ≤ 2*K) :
    2 + 4*K + 8*(K+1) + total Cut.fields cs ≤ 40*(K+1) := by
  have cost : total Cut.fields cs ≤ 10*cs.length + 4*total Cut.incidence cs := by
    clear length vacancies
    induction cs with
    | nil => simp [total]
    | cons c cs ih =>
      have h := per_cut pa pb cop q c (valid c (by simp))
      have g := ih (fun k mem => valid k (List.mem_cons_of_mem _ mem))
      simp only [total,List.length_cons]
      omega
  omega

end PalletLoading.Spare
