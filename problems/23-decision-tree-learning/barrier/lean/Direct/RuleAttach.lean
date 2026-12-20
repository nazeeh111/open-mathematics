import Direct.Rule

/-! Substituting rules, changing base and adjoining fixed pins. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} {D T U P : Finset I} {x y z : Input I} {l h a b : ℕ}
  {q c d v : ℝ} {p p' : Test I}

theorem Serve.combine (s : Serve D l h q c p)
    (step : ∀ T y, ok D l h T →
      Serve D a b q (weightP q T) (fun P x => p' P x ∧ agrees P x T y))
    (sub : ∀ P x, p' P x → p P x) : Serve D a b q c p' := by
  obtain ⟨R,r,cost,hit⟩ := s.get
  have next : ∀ T y, ∃ V : Rule I, ok D l h T →
      V.safe D a b ∧ V.eval (fee q) ≤ weightP q T ∧
      ∀ P x, p' P x ∧ agrees P x T y → 1 ≤ V.eval (reward P x) := by
    intro T y
    by_cases t : ok D l h T
    · obtain ⟨V,hV⟩ := (step T y t).get
      exact ⟨V,fun _ => hV⟩
    exact ⟨Rule.none,fun h => (t h).elim⟩
  choose F good using next
  apply Serve.from_rule (Rule.then_safe (F := F) r (fun T y k => (good T y k).1))
  · exact le_trans (r (fun T y => (F T y).eval (fee q)) (fee q)
      (fun T y t => (good T y t).2.1)) cost
  intro P x hp
  apply le_trans (hit P x (sub P x hp))
  refine r (reward P x) (fun T y => (F T y).eval (reward P x)) ?_
  intro T y t
  unfold reward
  split
  · exact (good T y t).2.2 P x ⟨hp,‹_›⟩
  exact (good T y t).1.reward_nn _ _

theorem Serve.change (s : Serve D l h q c p) (pos : 0 < q) (le : q ≤ v) :
    Serve D l h v c p := by
  obtain ⟨R,r,cost,hit⟩ := s
  refine ⟨R,r,le_trans (r (fee v) (fee q) ?_) cost,hit⟩
  intro T _ _
  exact pow_le_pow_left₀ (one_div_nonneg.mpr (pos.le.trans le))
    (one_div_le_one_div_of_le pos le) T.card

theorem Serve.discount (s : Serve D l h q c p) (pos : 0 < q) (le : q ≤ v) :
    Serve D l h v ((q/v)^l*c) p := by
  obtain ⟨R,r,cost,hit⟩ := s
  have vp := pos.trans_le le
  have nonneg := div_nonneg pos.le vp.le
  refine ⟨R,r,?_,hit⟩
  have e : R.eval (fun T y => (q/v)^l * fee q T y) ≤ (q/v)^l * c := by
    rw [R.mul]
    exact mul_le_mul_of_nonneg_left cost (pow_nonneg nonneg _)
  refine le_trans (r _ _ ?_) e
  intro T _ t
  have eq : 1/v = (q/v) * (1/q) := by field_simp
  unfold fee weightP
  rw [eq,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one nonneg ((div_le_one vp).mpr le) t.2.1)
    (pow_nonneg (one_div_nonneg.mpr pos.le) _)

variable [DecidableEq I]

theorem join_agree (ht : agrees P x T y) (hu : agrees (P \ T) x U z) :
    agrees P x (T ∪ U) (fixBits T y z) := by
  refine ⟨union_subset ht.1 (hu.1.trans sdiff_subset),?_⟩
  intro i hi
  by_cases t : i ∈ T
  · simp [fixBits,t,ht.2 i t]
  have u := (mem_union.mp hi).resolve_left t
  simp [fixBits,t,hu.2 i u]

theorem Serve.attach (s : Serve (D \ T) l h q c p) (pos : 0 < q)
    (inc : T ⊆ D) (y : Input I) :
    Serve D (T.card+l) (T.card+h) q (weightP q T * c)
      (fun P x => agrees P x T y ∧ p (P \ T) x) := by
  obtain ⟨R,r,cost,hit⟩ := s.get
  let F := fun U z => Rule.atom (T ∪ U) (fixBits T y z)
  have eq : ∀ U, ok (D \ T) l h U → (T ∪ U).card = T.card+U.card := by
    intro U u
    exact card_union_of_disjoint (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (u.1 b)).2 a)
  have good : ∀ U z, ok (D \ T) l h U → (F U z).safe D (T.card+l) (T.card+h) := by
    intro U z u
    apply Rule.atom_safe
    exact ⟨union_subset inc (u.1.trans sdiff_subset),
      by rw [eq U u]; exact Nat.add_le_add_left u.2.1 _,
      by rw [eq U u]; exact Nat.add_le_add_left u.2.2 _⟩
  apply Serve.from_rule (Rule.then_safe r good)
  · have paid : R.eval (fun U z => weightP q T * fee q U z) ≤ weightP q T*c := by
      rw [R.mul]
      exact mul_le_mul_of_nonneg_left cost (weightP_nonneg pos _)
    apply le_trans _ paid
    refine r (fun U z => (F U z).eval (fee q)) _ ?_
    intro U z u
    change weightP q (T ∪ U) ≤ weightP q T * weightP q U
    simp only [weightP,eq U u,pow_add,le_refl]
  rintro P x ⟨ht,hp⟩
  apply le_trans (hit (P \ T) x hp)
  refine r (reward (P \ T) x) (fun U z => (F U z).eval (reward P x)) ?_
  intro U z u
  change reward (P \ T) x U z ≤ reward P x (T ∪ U) (fixBits T y z)
  unfold reward
  by_cases h : agrees (P \ T) x U z
  · rw [if_pos h,if_pos (join_agree ht h)]
  rw [if_neg h]
  exact reward_nonneg _ _ _ _

end Direct.Primes.Flow
