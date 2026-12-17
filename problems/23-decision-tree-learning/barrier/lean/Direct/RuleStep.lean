import Direct.RuleAttach
import Direct.PrimeSigned

/-! One ordinary step, followed by an extra step on literal outcomes. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} {D B T U P : Finset I} {x y z : Input I} {k h a : ℕ}
  {q c d v : ℝ} {f : Fn I} {i : I} {b : Bool}

def demand (f : Fn I) (b : Bool) : Test I :=
  fun P x => ∀ y, Agrees P y x → f y = b

theorem demand.mono (force : demand f b P x) : Mono f P x :=
  fun y e => (force y e).trans (force x (fun _ _ => rfl)).symm

theorem elementary [DecidableEq I] (high : Highest f B) (data : Uses D f) (q : ℝ) :
    Serve D 1 1 q (2*B.card/q) (Mono f) := by
  let A := B ×ˢ (univ : Finset Bool)
  let F := fun j : I × Bool => Rule.atom {j.1} (fun _ => j.2)
  have safe : (Rule.collect A F).safe D 1 1 := by
    intro u v h
    refine sum_le_sum ?_
    intro j hj
    exact h {j.1} (fun _ => j.2) ⟨singleton_subset_iff.mpr
      (high.sub data (mem_product.mp hj).1),by simp,by simp⟩
  apply Serve.from_rule safe
  · change (∑ j ∈ A, weightP q ({j.1} : Finset I)) ≤ _
    simp only [weightP,card_singleton,pow_one,A,card_product,card_univ,
      Fintype.card_bool,sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro P x mono
  obtain ⟨j,hj⟩ := high.hits mono
  obtain ⟨hb,hp⟩ := mem_inter.mp hj
  have mem : (j,x j) ∈ A := mem_product.mpr ⟨hb,mem_univ _⟩
  have e : agrees P x {j} (fun _ => x j) := by
    refine ⟨singleton_subset_iff.mpr hp,?_⟩
    intro i hi
    rw [mem_singleton.mp hi]
  have good : (F (j,x j)).eval (reward P x) = 1 := if_pos e
  exact good.ge.trans (single_le_sum (s := A) (f := fun z => (F z).eval (reward P x))
    (fun z _ => reward_nonneg P {z.1} x (fun _ => z.2)) mem)

variable [DecidableEq I]

def Stage (I : Type) [DecidableEq I] (c : ℝ) (h : ℕ) :=
  ∀ {D : Finset I} {f : Fn I} {a : ℕ}, Uses D f → Low a f → ¬Flat f →
    Serve D 1 h ((a:ℝ)+c) 1 (Mono f)

def ceilingBase (a : ℕ) (c : ℝ) := min (2*a : ℝ) ((a:ℝ)+c)

theorem base_pos (ak : 0 < a) (cp : 0 ≤ c) : 0 < ceilingBase a c := by
  unfold ceilingBase
  have p : (0:ℝ) < a := by exact_mod_cast ak
  exact lt_min (by linarith) (by linarith)

theorem demand.restrict (all : demand f b P x) (t : agrees P x T y) :
    demand (pin T y f) b (P \ T) x := by
  intro z e
  apply all
  intro j hj
  by_cases mem : j ∈ T
  · exact (if_pos mem).trans (t.2 j mem).symm
  exact (if_neg mem).trans (e j (mem_sdiff.mpr ⟨hj,mem⟩))

theorem next_step (use : ∀ {D : Finset I} {f : Fn I}, Uses D f → Low a f → ¬Flat f →
      Serve D 1 h q 1 (Mono f)) (pos : 0 < q)
    (data : Uses D f) (low : Low a f) (no : ¬∃ i b, ZeroAt f i b)
    (T : Finset I) (y : Input I) (good : ok D 1 h T) :
    Serve D 2 (h+1) q (weightP q T)
      (fun P x => demand f false P x ∧ agrees P x T y) := by
  obtain ⟨sub,lo,hi⟩ := good
  by_cases width : T.card = 1
  · by_cases flat : Flat (pin T y f)
    · refine Serve.zero (weightP_nonneg pos T) ?_
      rintro P x ⟨forced,t⟩
      have e : pin T y f x = false := forced.restrict t x (fun _ _ => rfl)
      obtain ⟨i,hi⟩ := card_eq_one.mp width
      refine no ⟨i,y i,?_⟩
      intro z same
      have eq : fixBits T y z = z := by
        funext j
        by_cases mem : j ∈ T
        · have id := mem_singleton.mp (hi ▸ mem : j ∈ ({i}:Finset I))
          simp [fixBits,mem,id,same]
        exact if_neg mem
      have r := (flat z x).trans e
      simpa only [pin,eq] using r
    have s := (use (data.fix T y) (pin_low low T y) flat).attach pos sub y
    rw [width,mul_one,add_comm 1 h] at s
    exact s.relax le_rfl fun _ _ g => ⟨g.2,(g.1.restrict g.2).mono⟩
  exact (Serve.atom (q := q) (D := D) (l := 2) (h := h+1)
    (T := T) ⟨sub,by omega,by omega⟩ y).relax le_rfl fun _ _ p => p.2

theorem double_step (use : ∀ {D : Finset I} {f : Fn I}, Uses D f → Low a f → ¬Flat f →
      Serve D 1 h q 1 (Mono f)) (pos : 0 < q)
    (data : Uses D f) (low : Low a f) (nf : ¬Flat f) (no : ¬∃ i b, ZeroAt f i b) :
    Serve D 2 (h+1) q 1 (demand f false) :=
  (use data low nf).combine (next_step use pos data low no) fun _ _ g => g.mono

variable [Fintype I]

theorem cheap_rule (prior : Stage I c h) (hh : 1 ≤ h)
    (data : Uses D f) (low : Low a f) (nf : ¬Flat f) :
    Serve D 1 h (ceilingBase a c) 1 (Mono f) := by
  unfold ceilingBase
  obtain ⟨B,small,top⟩ := highest low nf
  have p : (0:ℝ) < a := by exact_mod_cast (card_pos.mpr top.ne).trans_le small
  by_cases l : 2*a ≤ (a:ℝ)+c
  · rw [min_eq_left l]
    have pos : 0 < 2*(a:ℝ) := by linarith
    apply ((elementary top data (2*(a:ℝ))).widen (Subset.refl _) le_rfl hh).relax _ (fun _ _ t => t)
    rw [div_le_one pos]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast small) (by norm_num)
  rw [min_eq_right (le_of_not_ge l)]
  exact prior data low nf

end Direct.Primes.Flow
