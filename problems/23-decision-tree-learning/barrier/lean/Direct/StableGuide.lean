import Direct.StableTail

/-! Recover the variables for the middle levels just by testing influence. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f p : Fn I}
  {P : Finset I} {d a b t : ℕ}

/-- The restricted learner can read this set directly from f. -/
def heavy (f : Fn I) := univ.filter fun i => Fintype.card (Input I) < 2*edges f i

theorem shift_cost (i : I) (f p : Fn I) :
    ham (f ∘ turn i) (p ∘ turn i) = ham f p :=
  Equiv.sum_comp (flipE i) (fun x => if f x = p x then 0 else 1)

theorem move (f p : Fn I) (i : I) : edges f i ≤ edges p i + 2*ham f p := by
  have h := triangle f p (f ∘ turn i)
  have j := triangle p (p ∘ turn i) (f ∘ turn i)
  rw [shift_cost,swap p f] at j
  unfold edges
  omega

theorem recognized (par : parityOn P p)
    (near : 4*ham f p < Fintype.card (Input I)) : heavy f = P := by
  ext i
  simp only [heavy,mem_filter,mem_univ,true_and]
  by_cases h : i ∈ P
  · refine iff_of_true ?_ h
    have eq : p ∘ turn i = negate p := by
      funext x
      simp only [Function.comp_apply,par x i,h,if_true,negate]
    have c : edges p i = Fintype.card (Input I) := by
      rw [edges,eq]
      have fact := opp p p
      simpa [ham] using fact
    have pay := move p f i
    rw [swap p f] at pay
    omega
  refine iff_of_false ?_ h
  have eq : p ∘ turn i = p := by
    funext x
    simp only [Function.comp_apply,par x i,h,if_false]
  have c : edges p i = 0 := by rw [edges,eq]; simp [ham]
  have pay := move f p i
  omega

/-- At the cut, admit precisely the predicate used by the algorithm.
No choice of the heavy set depends on the realizing tree. -/
def guided (d b : ℕ) : ℕ → Fn I → Prop
  | 0, f => (heavy f).card = d ∧ fromSet (heavy f) b d f
  | a+1, f => ∃ i, ∀ v, guided d b a (step f i v)

theorem compile (h : tailGood d t a f) (fit : d ≤ Fintype.card I)
    (small : 2^b*t < Fintype.card (Input I)) (pos : 1 ≤ b) (cap : b ≤ d) :
    guided d b a f := by
  induction a generalizing f with
  | zero =>
    rw [tailGood] at h
    obtain ⟨tree,low⟩ := h
    have u : d ≤ (univ : Finset I).card := by simpa using fit
    obtain ⟨Q,_,size,r,par,v⟩ := stable u (all_inputs f) tree
    have le : 2 * ham f r ≤ t := by omega
    have p : 2 ≤ 2^b := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) pos
    have near : 4*ham f r < Fintype.card (Input I) := by
      have v := Nat.mul_le_mul_right t p
      omega
    have best : 2^b*ham f r < Fintype.card (Input I) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : ham f r ≤ t)) small
    rw [guided,recognized par near]
    exact ⟨size,force_prefix tree par size cap best⟩
  | succ a ih =>
    rw [tailGood] at h
    obtain ⟨i,each⟩ := h
    rw [guided]
    exact ⟨i,fun v => ih (each v)⟩

/-- The finite form of the search guarantee. Counts are unnormalized.
A need not be all input coordinates. -/
theorem find_prefix (fit : d+a ≤ Fintype.card I) (real : Realized (d+a) f)
    (A : Finset I) (m t b : ℕ) (low : ∀ i ∈ A, m ≤ edges f i)
    (almost : d*Fintype.card (Input I) ≤ (A.card+1-2^a)*m + t)
    (small : 2^b*(2^a*t) < Fintype.card (Input I)) (pos : 1 ≤ b) (cap : b ≤ d) :
    guided d b a f :=
  compile (minimum fit real A m t low almost) (by omega) small pos cap

end Direct.Stability
