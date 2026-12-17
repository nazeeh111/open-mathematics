import Direct.DepthMass

/-! Group primes omitting the root by a prime of the first child.
Account separately for the case that this already forces the second child. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

open Direct.Primes.Flow (demand)
variable {I J : Type} [DecidableEq I] {D T S U : Finset I} {f g : Fn I}
  {b c : Bool} {i : I} {z y : Input I} {d : ℕ} {w : Bool → ℝ} {M : ℝ}
  {A : Finset J} {P : J → Finset I} {x : J → Input I}

def Signed (A : Finset J) (P : J → Finset I) (x : J → Input I) (f : Fn I) (b : Bool) :=
  Distinct A P x ∧ ∀ j ∈ A, tagged f b (P j) (x j)

def Below (w : Bool → ℝ) (f : Fn I) (b : Bool) (M : ℝ) :=
  ∀ {J : Type} {A : Finset J} {P : J → Finset I} {x : J → Input I},
    Signed A P x f b → mass w A P x ≤ M

def BoundAt (I : Type) (d : ℕ) (w : Bool → ℝ) (M : ℝ) :=
  ∀ {f : Fn I} {b : Bool}, Realized d f → Avoid f b → Below w f b M

omit [DecidableEq I] in
theorem Signed.sub (v : Signed A P x f b) {E : Finset J} (h : E ⊆ A) :
    Signed E P x f b := ⟨v.1.restrict h,fun j hj => v.2 j (h hj)⟩

omit [DecidableEq I] in
theorem Signed.valid (v : Signed A P x f b) : Valid A P x f :=
  ⟨v.1,fun j h => (v.2 j h).1⟩

omit [DecidableEq I] in
theorem mono_bound (w : Bool → ℝ) (h : ¬Avoid f b) : Below w f b 1 := by
  have e : ∀ y, f y = b := fun y => by by_contra ne; exact h ⟨y,ne⟩
  have flat : Flat f := fun y z => (e y).trans (e z).symm
  intro J A P x v
  have card := one v.1 v.valid.2 flat
  have paid : ∀ j ∈ A, cost w (P j) (x j) = 1 := by
    intro j hj
    simp [cost,(v.2 _ hj).1.empty flat]
  rw [mass,sum_congr rfl paid,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card

theorem root_mass (cp : ∀ b, 0 ≤ w b) (v : Signed A P x f b)
    (hit : ∀ j ∈ A, i ∈ P j ∧ x j i = c) (bound : Below w (step f i c) b M) :
    mass w A P x ≤ M*w c := by
  have s : Includes A P x {i} (fun _ => c) := by
    intro j hj
    refine ⟨singleton_subset_iff.mpr (hit _ hj).1,?_⟩
    intro k hk
    rw [mem_singleton.mp hk]
    exact (hit _ hj).2
  have r : Signed A (fun j => P j \ {i}) x (step f i c) b := by
    refine ⟨v.1.without s,?_⟩
    intro j h
    exact ⟨down_many (v.2 _ h).1 (s _ h).1 (s _ h).2,
      (step_same (hit _ h).2).trans (v.2 _ h).2⟩
  rw [mass_factor w s,cost,prod_singleton]
  exact mul_le_mul_of_nonneg_right (bound r) (cp c)

def bucket (S : Finset I) (z : Input I) (i : I) (c : Bool) (T : Finset I) (y : Input I) :=
  (i ∈ S → z i = c) ∧ T ⊆ S.erase i ∧ Agrees T z y

def together (A : Finset J) (P : J → Finset I) (x : J → Input I) (i : I)
    (c : Bool) (T : Finset I) (y : Input I) :=
  ∀ j ∈ A, bucket (P j) (x j) i c T y

theorem together.inc (h : together A P x i c T y) : Includes A P x T y :=
  fun j hj => ⟨(h j hj).2.1.trans (erase_subset _ _),(h j hj).2.2⟩

theorem together.sub (h : together A P x i c T y) {E : Finset J} (inc : E ⊆ A) :
    together E P x i c T y := fun j hj => h j (inc hj)

theorem from_left (left : tagged (step f i c) b T y) (same : Agrees T z y) :
    demand (step f i c) b T z := fun w h => left.demands w fun i hi =>
    (h i hi).trans (same i hi)

/-- If the left prime suffices on the right, it already forces f.
There can be no extra pin, even at the root. -/
theorem free_right (pos : ∀ b, 0 ≤ w b) (v : Signed A P x f b)
    (h : together A P x i c T y) (left : tagged (step f i c) b T y)
    (free : ¬Avoid (pin T y (step f i (!c))) b) :
    mass w A P x ≤ cost w T y := by
  apply fixed_mass pos v.1 h.inc
  intro j hj
  obtain ⟨sub,same⟩ := h.inc _ hj
  have right : demand (step f i (!c)) b T (x j) := by
    intro w agree
    have eq : fixBits T y w = w := by
      funext l
      by_cases mem : l ∈ T
      · exact (if_pos mem).trans ((same _ mem).symm.trans (agree l mem).symm)
      exact if_neg mem
    by_contra bad
    exact free ⟨w,by rw [pin,eq];exact bad⟩
  have m := fuse (from_left left same) right
  rw [union_idempotent] at m
  exact Subset.antisymm ((v.2 _ hj).remove sub m) sub

theorem forced_root (pos : ∀ b, 0 ≤ w b) (v : Signed A P x f b)
    (h : together A P x i c T y) (left : tagged (step f i c) b T y)
    (root : ∀ j ∈ A, i ∈ P j) :
    mass w A P x ≤ w c*cost w T y := by
  by_cases ne : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne]
    simpa only [mass,sum_empty] using mul_nonneg (pos c)
      (cost_nn pos T y)
  obtain ⟨l,hl⟩ := ne
  have out : i ∉ T := fun t => (mem_erase.mp ((h l hl).2.1 t)).1 rfl
  have inc := extend_pins (i := i) h.inc c (fun _ => True)
    (fun j hj _ => ⟨root _ hj,(h _ hj).1 (root _ hj)⟩)
  have s : Includes A P x (insert i T) (Function.update y i c) := by
    exact fun j hj => inc j (in_portion.mpr ⟨hj,trivial⟩)
  have t : ∀ j ∈ A, P j = insert i T := fun j hj => add_root
    (h _ hj).2.1 (root _ hj) ((h _ hj).1 (root _ hj))
    (from_left left (h _ hj).2.2) (v.2 _ hj)
  have e := fixed_mass pos v.1 s t
  have eq : cost w (insert i T) (Function.update y i c) = w c*cost w T y := by
    have agree : Agrees T (Function.update y i c) y := by
      intro j hj
      exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    rw [cost,prod_insert out,Function.update_self]
    exact congrArg (fun v => w c*v) (cost_same w agree)
  rwa [eq] at e

end Direct.Primes.Depth
