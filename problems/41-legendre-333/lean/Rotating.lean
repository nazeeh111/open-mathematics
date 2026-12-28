import Coverage
import Sharp

/-!
Two concrete projected arrays from the rotating-column calculation.
All finite checks reduce in the kernel. We prove which multipliers can
lift without specifying the locations of signs in any mixed triple.
-/
namespace Legendre.Rotating
open Finset
open Sharp (dig entry tally ac)
abbrev I := ZMod 333
abbrev P := ZMod 111
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000

-- At position i take the ith base-four digit d, beginning at the
-- units digit, and read the integer 2d-3.
def left : ℕ := 2642021038878267108660377136503123663891831180127581991390535903862
def right : ℕ := 4228447067316335376152910306919777325561285072161962773771305008533

theorem totals : tally (dig left) 111 = 167 ∧ tally (dig right) 111 = 167 := by
  decide +kernel

theorem complement : (List.range 111).all (fun j =>
    decide (ac left j + ac right j = (if j = 0 then 668 else 501))) = true := by
  decide +kernel

theorem projected : Relaxation (entry left) (entry right) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact ⟨Sharp.total totals.1, Sharp.eligible _⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨Sharp.total totals.2, Sharp.eligible _⟩
  · intro j
    have h := of_decide_eq_true (List.all_eq_true.mp complement j.val
      (List.mem_range.mpr j.val_lt))
    rw [Sharp.identity totals.1, Sharp.identity totals.2]
    have hz : j.val = 0 ↔ j = 0 := by simp
    simp only [hz] at h
    split_ifs at * <;> omega

theorem lag37 : corr (entry left) 37 = 35 ∧ corr (entry right) 37 = -41 := by
  rw [Sharp.identity totals.1, Sharp.identity totals.2]
  decide +kernel

def firstTest (n : ℕ) : P := if n = left then 2 else 21
def probes (n : ℕ) : List P := if n = left then [11,29,3] else [95,43,11]
def images (n : ℕ) : List P :=
  if n = left then [2,14,20,29,32,68,89,92,98]
  else [21,33,43,44,53,63,71,75,81,82,83,84,86,97,99,102,107,108]

def shape (u : P) := u = 1 ∨ u = 10 ∨ u = 100
instance (u : P) : Decidable (shape u) := by unfold shape; infer_instance

def accepts (n : ℕ) (u v : P) : Bool :=
  let c := v - u * firstTest n
  (probes n).all (fun j => decide (entry n (u*j+c) = entry n j))

theorem imageCheck (n : ℕ) (hn : n=left ∨ n=right) : ∀ i : P,
    entry n i = entry n (firstTest n) → i ∈ images n := by
  rcases hn with rfl|rfl <;> decide +kernel

def check (n : ℕ) : Bool := (List.range 111).all fun k =>
  (images n).all fun v => decide (accepts n k v = true →
    shape k ∧ v = (k:P)*firstTest n)

theorem checked : check left = true ∧ check right = true := by decide +kernel

/-- Four specified letters already force the only possible affine maps. -/
theorem affine {n : ℕ} (hn : n=left ∨ n=right) (u d : P)
    (h : ∀ j, entry n (u*j+d) = entry n j) : shape u ∧ d=0 := by
  let v := u * firstTest n + d
  have hv : v ∈ images n := imageCheck n hn v (h (firstTest n))
  have q : check n = true := hn.elim (fun e => e.symm ▸ checked.1)
                                      (fun e => e.symm ▸ checked.2)
  have s := List.all_eq_true.mp (List.all_eq_true.mp q u.val
    (List.mem_range.mpr u.val_lt)) v hv
  rw [ZMod.natCast_zmod_val] at s
  have ha : accepts n u v = true := by
    unfold accepts
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    simp only [v,add_sub_cancel_left]
    exact h j
  obtain ⟨hh,e⟩ := of_decide_eq_true s ha
  exact ⟨hh,add_left_cancel (e.trans (add_zero _).symm)⟩

theorem projected_map {x : I → ℤ} {u d : I} (hu : IsUnit u)
    (h : ∀ i, x (u*i+d) = x i) (j : P) :
    project p111 x (cut111 u*j+cut111 d) = project p111 x j := by
  let a := (Units.mulLeft hu.unit).trans (Equiv.addRight d)
  let b := (Units.mulLeft (hu.map cut111).unit).trans (Equiv.addRight (cut111 d))
  have fa : ∀ i, a i = u*i+d := fun i => by
    change ↑hu.unit * i + d = _
    rw [hu.unit_spec]
  have fb : ∀ i, b i = cut111 u*i+cut111 d := fun i => by
    change ↑(hu.map cut111).unit * i + cut111 d = _
    rw [(hu.map cut111).unit_spec]
  rw [← fb]
  refine project_permute p111 x a b ?_ (fun i => by rw [fa,h]) j
  intro i
  rw [fa,fb]
  change cut111 (u*i+d) = cut111 u*cut111 i + cut111 d
  rw [map_add,map_mul]

theorem lag_sum (x : I → ℤ) :
    corr (project p111 x) 37 = corr x 37 + corr x 148 + corr x 259 := by
  have h : (univ.filter fun i : I => p111 i = 37) = {37,148,259} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    revert i
    decide +kernel
  rw [project_corr,project,← sum_filter,h, sum_insert (by decide),
    sum_insert (by decide),sum_singleton,add_assoc]

theorem invariant {x : I → ℤ} {u d : I} (hu : IsUnit u)
    (h : ∀ i, x (u*i+d) = x i) (j : I) : corr x (u*j) = corr x j := by
  let a := (Units.mulLeft hu.unit).trans (Equiv.addRight d)
  have fa : ∀ i, a i = u*i+d := fun i => by
    change ↑hu.unit * i + d = _
    rw [hu.unit_spec]
  unfold corr
  rw [← Equiv.sum_comp a (fun i => x i*x (i+u*j))]
  apply sum_congr rfl
  intro i _
  rw [fa,h,show u*i+d+u*j = u*(i+j)+d by ring,h]

theorem lag_map : ∀ u : I, shape (cut111 u) →
    (u=1 ∨ u=10 ∨ u=100) ∨
    (u*37=148 ∧ u*148=259) ∨ (u*37=259 ∧ u*259=148) := by
  decide +kernel

theorem no_offset : ∀ d : I, cut111 d=0 → cut9 d=0 → d=0 := by decide +kernel

/-- Every affine stabilizer of every sum-one integral lift is literal,
and its unit is one of 1, 10 and 100. No condition on the partner. -/
theorem lift {n : ℕ} (hn : n=left ∨ n=right) {x : I → ℤ}
    (p : project p111 x = entry n)
    {u d : I} (hu : IsUnit u) (h : ∀ i, x (u*i+d) = x i) :
    (u=1 ∨ u=10 ∨ u=100) ∧ d=0 := by
  have q := projected_map hu h
  rw [p] at q
  obtain ⟨s,k⟩ := affine hn _ _ q
  have ht : ¬ (3:ℤ) ∣ corr (project p111 x) 37 := by
    rw [p]
    rcases hn with rfl | rfl
    · rw [lag37.1]; decide
    · rw [lag37.2]; decide
  have unit : u=1 ∨ u=10 ∨ u=100 := by
    rcases lag_map u s with a | ⟨a,b⟩ | ⟨a,b⟩
    · exact a
    · have r := invariant hu h 37
      have t := invariant hu h 148
      rw [a] at r
      rw [b] at t
      exact False.elim (ht ⟨corr x 37, by rw [lag_sum,t,r]; ring⟩)
    · have r := invariant hu h 37
      have t := invariant hu h 259
      rw [a] at r
      rw [b] at t
      exact False.elim (ht ⟨corr x 37, by rw [lag_sum,t,r]; ring⟩)
  have mass : (∑ i, x i) = 1 := by
    rw [← project_sum p111, p]
    rcases hn with rfl|rfl
    · exact Sharp.total totals.1
    · exact Sharp.total totals.2
  let a := (Units.mulLeft hu.unit).trans (Equiv.addRight d)
  have fa : ∀ i, a i = u*i+d := fun i => by
    change ↑hu.unit * i + d = _
    rw [hu.unit_spec]
  have z := congrArg cut9 (fixed_center x mass a u d fa (fun i => by rw [fa,h]))
  have un : cut9 u=1 := by rcases unit with rfl|rfl|rfl <;> decide
  rw [map_add,map_mul,un,one_mul] at z
  exact ⟨unit,no_offset d k (add_left_cancel (z.symm.trans (add_zero _).symm))⟩

theorem literal {n : ℕ} (hn : n=left ∨ n=right) {x : I → ℤ}
    (p : project p111 x = entry n) {u : I} (hu : IsUnit u)
    (h : Multiplier x u) (ne : u ≠ 1) : Fixed x 10 := by
  obtain ⟨d,k⟩ := h
  obtain ⟨s,rfl⟩ := lift hn p hu k
  have f : Fixed x u := fun i => by simpa using k i
  rcases s with t|rfl|rfl
  · exact False.elim (ne t)
  · exact f
  · have g := f.mul f
    rw [show (100:I) * 100 = 10 by decide] at g
    exact g

end Legendre.Rotating
