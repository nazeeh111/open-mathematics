import Direct.RepeatPruneMass
import Direct.RepeatPruneTrace

/-!
# Skipping tests in a fresh decision tree

The induction compares the target on the original and retained faces.
Only the original continuation pays for unresolved stops and marked
pivotal tests. It therefore pays for both original children, even when
just one of them is promoted. The main result is `skipping_tests`.
-/

open UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Prune
open Cut

variable {I : Type} [DecidableEq I] [Fintype I] {A F : Face I} {i : I}
    {f : Input I → Bool} {M : Marking I} {τ : ℚ}

/-- Sum of the joint pivotal masses over the marked vertices strictly
above the cutoff. Descending always appends the original answer. -/
def markedSum (f : Input I → Bool) : Marking I → Face I → DT I → ℕ → ℚ
  | _, _, .leaf _, _ => 0
  | _, _, .ask _ _ _, 0 => 0
  | M, A, .ask i l r, d + 1 =>
      (if M [] A i then joint f A i else 0) +
        (markedSum f (side M false) (pin A i false) l d +
         markedSum f (side M true) (pin A i true) r d)

/-- Half of the marked mass conditional on the original path. -/
def reserve (f : Input I → Bool) (M : Marking I) (A : Face I) (t : DT I) (d : ℕ) :=
  2^width A * markedSum f M A t d / 2

def charge (f : Input I → Bool) (M : Marking I) (A : Face I) (i : I) :=
  if M [] A i then influence f A i else 0

theorem charge_nonneg (f : Input I → Bool) (M : Marking I) (A : Face I) (i : I) :
    0 ≤ charge f M A i := by
  unfold charge
  split
  · exact influence_nonneg _ _ _
  exact le_rfl

theorem reserve_node (f : Input I → Bool) (M : Marking I) (a : A i = none)
    (l r : DT I) (d : ℕ) :
    2 * reserve f M A (.ask i l r) (d+1) =
      charge f M A i + reserve f (side M false) (pin A i false) l d +
        reserve f (side M true) (pin A i true) r d := by
  simp only [reserve,markedSum,width_pin a,pow_succ,charge,influence_eq f a]
  split <;> ring

theorem skip_payment (rate : 0 ≤ τ) (fail : ¬ Pass f τ M A F i) :
    min (influence f A i) (influence f F i) ≤ charge f M A i + τ := by
  by_cases m : M [] A i
  · rw [charge,if_pos m]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right rate)
  rw [charge,if_neg m,zero_add]
  by_cases h : τ ≤ influence f A i
  · have bad : ¬ τ ≤ influence f F i := fun h' => fail ⟨m,h,h'⟩
    exact (min_le_right _ _).trans (le_of_not_ge bad)
  exact (min_le_left _ _).trans (le_of_not_ge h)

def potential (f : Input I → Bool) (τ : ℚ) (M : Marking I)
    (A F : Face I) (t : DT I) (d : ℕ) :=
  dist (rest f A) (rest f F) + unresolved t d + reserve f M A t d + d * τ / 2

theorem keep_budget (f : Input I → Bool) (M : Marking I) (rate : 0 ≤ τ)
    (a : A i = none) (e : F i = none) (l r : DT I) (d : ℕ) :
    potential f τ (side M false) (pin A i false) (pin F i false) l d +
      potential f τ (side M true) (pin A i true) (pin F i true) r d ≤
        2 * potential f τ M A F (.ask i l r) (d+1) := by
  simp only [potential,unresolved,Nat.cast_succ,add_mul,one_mul]
  linarith only [dist_pin f a e,reserve_node f M a l r d,charge_nonneg f M A i,rate]

theorem skip_budget (rate : 0 ≤ τ) (a : A i = none) (fail : ¬ Pass f τ M A F i)
    (l r : DT I) (d : ℕ) :
    potential f τ (side M false) (pin A i false) F l d +
      potential f τ (side M true) (pin A i true) F r d ≤
        2 * potential f τ M A F (.ask i l r) (d+1) := by
  simp only [potential,unresolved,Nat.cast_succ,add_mul,one_mul]
  linarith only [skip_loss (F := F) f a,skip_payment rate fail,reserve_node f M a l r d]

omit [Fintype I] in
theorem exact_children {l r : DT I} (a : A i = none)
    (exact_on : ∀ x, Fits A x → (Tree.ask i l r).run x = f x) :
    (∀ x, Fits (pin A i false) x → l.run x = f x) ∧
    (∀ x, Fits (pin A i true) x → r.run x = f x) := by
  constructor <;> intro x fit <;> obtain ⟨h,e⟩ := (fits_pin a).mp fit <;>
    simpa [Tree.run,e] using exact_on x h

/-- Induction at any vertex reached after an arbitrary combination of
retained and skipped answers. The child on a skip is selected by the
potential before further pruning. -/
theorem skipping_aux (f : Input I → Bool) (τ : ℚ) (t : DT I)
    (M : Marking I) (A F : Face I) (d : ℕ)
    (rate : 0 ≤ τ) (fr : Fresh t A) (exact_on : ∀ x, Fits A x → t.run x = f x)
    (u : Under F A) :
    ∃ o, Trim f τ M A F d t o ∧ error f F o ≤ potential f τ M A F t d := by
  induction t generalizing M A F d with
  | leaf b =>
    refine ⟨_,.leaf,?_⟩
    have same : rest (Tree.leaf (I := I) b).run F = rest f A := by
      funext x
      exact exact_on _ (write_fits A x)
    simp only [error,same,potential,unresolved,reserve,markedSum,mul_zero,zero_div,add_zero]
    rw [dist_symm]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) rate) zero_le_two)
  | ask i l r il ir =>
    cases d with
    | zero =>
      refine ⟨_,.stop,?_⟩
      simp only [potential,unresolved,reserve,markedSum,mul_zero,zero_div,Nat.cast_zero,
        zero_mul,add_zero]
      exact (dist_le_one _ _).trans (le_add_of_nonneg_left (dist_nonneg _ _))
    | succ d =>
      rw [Fresh] at fr
      obtain ⟨a,fl,fr⟩ := fr
      obtain ⟨el,er⟩ := exact_children a exact_on
      have lo := il (side M false) (pin A i false)
      have hi := ir (side M true) (pin A i true)
      by_cases pass : Pass f τ M A F i
      · obtain ⟨v,tv,hv⟩ := lo (pin F i false) d fl el (u.both i false)
        obtain ⟨w,tw,hw⟩ := hi (pin F i true) d fr er (u.both i true)
        refine ⟨_,.keep u a pass tv tw,?_⟩
        have budget := (add_le_add hv hw).trans (keep_budget f M rate a (u.free a) l r d)
        rw [error_ask f (u.free a)] at budget
        exact le_of_mul_le_mul_left budget zero_lt_two
      have budget := skip_budget rate a pass l r d
      by_cases low : potential f τ (side M false) (pin A i false) F l d ≤
          potential f τ M A F (.ask i l r) (d+1)
      · obtain ⟨v,tv,hv⟩ := lo F d fl el (u.drop a false)
        exact ⟨_,.left pass tv,hv.trans low⟩
      obtain ⟨w,tw,hw⟩ := hi F d fr er (u.drop a true)
      exact ⟨_,.right pass tw,hw.trans (by linarith only [budget,low])⟩

/-- For any marking, a fresh pruned tree obeys the original leaf and
read budgets, the depth cutoff and both influence tests. The certificate
gives the original occurrence and face of every retained test. -/
theorem skipping_tests (t : DT I) (M : Marking I) (D : ℕ) (τ : ℚ)
    (fr : Fresh t blank) (rate : 0 ≤ τ) :
    ∃ o, Trim t.run τ M blank blank D t o ∧
      Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ t.leaves ∧
      (∀ j, occurs j o ≤ occurs j t) ∧
      Supported (fun F i => F i = none ∧ τ ≤ influence t.run F i) blank o ∧
      dist t.run o.run ≤ (t.leaves : ℚ) / 2^D + markedSum t.run M blank t D / 2 +
        D * τ / 2 := by
  obtain ⟨o,h,budget⟩ := skipping_aux t.run τ t M blank blank D rate fr (fun _ _ => rfl)
    (Under.refl _)
  refine ⟨o,h,h.fresh,h.depth_le,h.leaves_le,h.occurs_le,h.strong,?_⟩
  simp only [error,potential,rest_blank,dist_self,zero_add,reserve,width_blank,pow_zero,
    one_mul] at budget
  exact budget.trans (add_le_add (add_le_add (unresolved_bound t D) le_rfl) le_rfl)

end Direct.Repetition.Prune
