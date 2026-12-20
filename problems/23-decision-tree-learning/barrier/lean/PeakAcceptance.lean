import Direct.PeakExit

/-! A standalone reading of the degree rule with real relative slack, the
prediction guarantee and finite results used for the lower bound. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace CheckPeak
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {h : ℝ} {g t r : ℕ}

def table (K : Type) [Field K] (T : UniformBarrier.Tree I) (S : Finset I) : K :=
  if T.run (fun i => decide (i ∈ S)) then 1 else 0

def useful {K : Type} [Field K] (h : ℝ) (g : ℕ) (p : Finset I → K) (i : I) :=
  let a := fun S : Finset I => ∑ X ∈ S.powerset, (-1:K)^(S.card-X.card)*p X
  ∃ S : Finset I, i ∈ S ∧ a S ≠ 0 ∧
    ∀ Y : Finset I, a Y ≠ 0 → (Y.card : ℝ) ≤ (1+h)*S.card+g

def admissible {K : Type} [Field K] (h : ℝ) (g r : ℕ) (p : Finset I → K) :
    UniformBarrier.Tree I → Prop
  | .leaf _ => True
  | .ask i l u => Direct.Band.height (.ask i l u) ≤ r ∨
    useful h g p i ∧ admissible h g r (fun S => p (S.erase i)) l ∧
                     admissible h g r (fun S => p (insert i S)) u

omit [Fintype I] [DecidableEq I] in
theorem check_rule {K : Type} [Field K] {p : Finset I → K} {i : I} (hh : 0 ≤ h)
    (ok : Direct.Peak.permits (Direct.Peak.cutoff h g) p i) : useful h g p i := by
  obtain ⟨S,m,n,s⟩ := ok
  exact ⟨S,m,n,fun Y e => (Direct.Peak.cutoff_ok hh).mp (s Y e)⟩

omit [Fintype I] in
theorem from_strict {K : Type} [Field K] (hh : 0 ≤ h) (p : Finset I → K)
    (T : UniformBarrier.Tree I) (ok : Direct.Peak.follows (Direct.Peak.cutoff h g) p T) :
    admissible h g 0 p T := by
  induction T generalizing p with
  | leaf => exact trivial
  | ask i l u hl hu =>
    obtain ⟨x,y,z⟩ := ok
    exact Or.inr ⟨check_rule hh x,hl _ y,hu _ z⟩

omit [Fintype I] in
theorem from_tail (hh : 0 ≤ h) (p : Finset I → ℚ) (T : UniformBarrier.Tree I)
    (ok : Direct.Peak.lastLevels (Direct.Peak.cutoff h g) r p T) :
    admissible h g r p T := by
  induction T generalizing p with
  | leaf => exact trivial
  | ask i l u hl hu =>
    rcases ok with d|⟨x,y,z⟩
    · exact Or.inl d
    exact Or.inr ⟨check_rule hh x,hl _ y,hu _ z⟩

theorem accepted (K : Type) [Field K] (T : UniformBarrier.Tree I) (hh : 0 ≤ h)
    (d : (h = 0 ∧ Direct.Band.height T ≤ t*(g+1)) ∨
      h*Direct.Band.height T + (g+1 : ℝ) < (1+h/2)^t*(g+1 : ℝ)) :
    ∃ L : UniformBarrier.Tree I, (∀ x, L.run x = T.run x) ∧ admissible h g 0 (table K T) L ∧
      Direct.Band.height L ≤ t*Direct.Band.height T ∧
      L.leaves ≤ 2^(t*Direct.Band.height T) := by
  obtain ⟨L,eq,yes,e,c⟩ := Direct.Peak.exact_upper K T hh (g := g) (t := t) d
  exact ⟨L,eq,from_strict hh _ _ yes,e,c⟩

theorem quadratic (K : Type) [Field K] (T : UniformBarrier.Tree I) :
    ∃ L : UniformBarrier.Tree I, (∀ x, L.run x = T.run x) ∧ admissible 0 0 0 (table K T) L ∧
      Direct.Band.height L ≤ Direct.Band.height T ^ 2 ∧
      L.leaves ≤ 2^(Direct.Band.height T ^ 2) := by
  simpa only [pow_two] using
    (accepted K T (g := 0) (t := Direct.Band.height T) (le_refl 0) (Or.inl ⟨rfl,by simp⟩))

theorem weak (T : UniformBarrier.Tree I) (hh : 0 ≤ h) (a : 0 < r)
    (d : (h = 0 ∧ Direct.Band.height T ≤ r+t*(g+1)) ∨
      h*Direct.Band.height T + (g+1 : ℝ) < (1+h/2)^t*(h*r+(g+1 : ℝ))) :
    ∃ L : UniformBarrier.Tree I, admissible h g r (table ℚ T) L ∧
      Direct.Band.height L ≤ r+t*Direct.Band.height T ∧
      L.leaves ≤ 2^(r+t*Direct.Band.height T) ∧
      2*(2:ℚ)^(Fintype.card I) ≤ 2^r *
        ∑ S ∈ (univ : Finset I).powerset,
          (if table ℚ T S = table ℚ L S then (1:ℚ) else -1) := by
  obtain ⟨L,yes,e,c,b⟩ := Direct.Peak.weak_upper T hh a (g := g) (t := t) d
  have eq : Direct.Band.gap univ ∅ (Direct.Band.observe ℚ T) L =
      ∑ S ∈ (univ : Finset I).powerset,
        (if table ℚ T S = table ℚ L S then (1:ℚ) else -1) := by
    apply sum_congr rfl
    intro S _
    rw [union_empty]
    change Direct.Band.signVal (Direct.Band.observe ℚ T) S *
        Direct.Band.signVal (Direct.Band.observe ℚ L) S =
      (if Direct.Band.observe ℚ T S = Direct.Band.observe ℚ L S then 1 else -1)
    cases x : T.run (Direct.Band.point S) <;> cases y : L.run (Direct.Band.point S) <;>
      norm_num [Direct.Band.signVal,Direct.Band.observe,x,y]
  rw [eq] at b
  exact ⟨L,from_tail hh _ _ yes,e,c,b⟩

open Direct.Peak

theorem compare (x : Contest.Test) (d : x.a < x.b) :
    (x.leftValid → x.dropLeft = false) ∧ (x.rightValid → x.dropLeft = true) :=
  Contest.Test.safe x d

theorem countLevels (A B : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, A i ≤ A (i+1) + B i) (last : A n = 0) :
    (∑ i ∈ range n, 2^i*A i) ≤ 2*(∑ i ∈ range n, 2^i*B i) :=
  Markers.bounded A B n step last

omit [Fintype I] in
theorem boundary (S : Finset I) (v : ℕ → I) (pos : I → ℕ) {i q k w b : ℕ}
    (path : ∀ j, i+j ≤ q+b+2 → pos (v j) = i+j)
    (start : i ≤ q) (cap : S.card*w < k) (round : k ≤ b*w) :
    ∃ t, i+t < q+b+2 ∧ v t ∉ S ∧ ∀ j < t, v j ∈ S :=
  Exit.single S v pos path start cap round

theorem wins {Ω : Type} (S : Finset Ω) {F J : Ω → ℕ}
    (ok : Forecast.Process Ω S F J) (f j : ℕ) :
    (4/3 : ℚ)^f * (1/2 : ℚ)^j * (S.filter fun x => f ≤ F x ∧ J x ≤ j).card ≤ S.card :=
  Forecast.tail ok f j

theorem coincidence {Ω : Type} (S : Finset Ω) {F J : Ω → ℕ}
    (ok : Forecast.Process Ω S F J) (f : ℕ) :
    2^f * (S.filter fun x => f ≤ F x ∧ J x = 0).card ≤ S.card :=
  Forecast.hit ok f

theorem pack (A : Finset ℕ) {H : ℕ} (h : 0 < H) :
    ∃ T ⊆ A, (∀ i ∈ T, ∀ j ∈ T, i < j → i+H ≤ j) ∧ A.card ≤ H*T.card :=
  Windows.pack A h

theorem expBound (T : UniformBarrier.Tree I) {u d L : ℕ}
    (mass : Fintype.card (Input I) ≤ 2^u *
      (univ.filter fun x : Input I => L ≤ (T.tested x).card).card) (w : d+u ≤ L) :
    2^d ≤ T.leaves := exponent T mass w

#print axioms accepted
#print axioms quadratic
#print axioms weak
#print axioms compare
#print axioms countLevels
#print axioms boundary
#print axioms wins
#print axioms coincidence
#print axioms pack
#print axioms expBound
#print axioms Exit.recover
#print axioms Records.union_size
#print axioms Delay.padded
#print axioms Windows.any_hit
#print axioms Isolation.blocked
#print axioms Markers.reserve
#print axioms Direct.Peak.smaller
#print axioms Direct.Peak.cost
end CheckPeak
