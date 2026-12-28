import Direct.FairGrid

/-! Eventual polynomial size for every qualifying graph rule.
Budget sequences are arbitrary functions. No computability or
monotonicity of the sequence is a hypothesis. -/
open UniformBarrier Finset
noncomputable section
namespace Direct.FairGrid
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8000

/-- Eventually q/h² ≤ 1/2 - 1/(4M). -/
def Below (q : ℕ → ℕ) : Prop :=
  ∃ M H : ℕ, 0 < M ∧ ∀ h ≥ H, 4*M*q h+h*h ≤ 2*M*(h*h)

def Good {I : Type} {h : ℕ} (f : Grid h → Input I → Bool) (s : ℕ) : Prop :=
  ∀ G w, solution G w → Triples.Cheap (f G) s

def Approx {I : Type} [DecidableEq I] [Fintype I] (f : Input I → Bool)
    (b p d : ℕ) : Prop :=
  ∃ T : UniformBarrier.Tree I, T.leaves ≤ b ∧
    d*(univ.filter fun x => T.run x ≠ f x).card ≤ p*Fintype.card (Input I)

/-- The bound s^a is uniform over input length and grid size. -/
def PromisePower (q : ℕ → ℕ) (p d : ℕ) : Prop :=
  ∃ a H : ℕ, ∀ h ≥ H, ∀ s : ℕ, ∀ (I : Type) [DecidableEq I] [Fintype I],
    ∀ f : Grid h → Input I → Bool, answers (q h) f → Good f s →
    ∀ G, Approx (f G) (s^a) p d

/-- A power of the largest of s, the input length and h² absorbs
all fixed polynomial coefficients at sufficiently large dimensions. -/
def JointPower (q : ℕ → ℕ) (p d : ℕ) : Prop :=
  ∃ a H : ℕ, ∀ h ≥ H, ∀ s : ℕ, ∀ (I : Type) [DecidableEq I] [Fintype I],
    ∀ f : Grid h → Input I → Bool, answers (q h) f → Good f s →
    ∀ G, Approx (f G) (max s (max (Fintype.card I) (h*h)) ^ a) p d

variable {q : ℕ → ℕ} {p d : ℕ}

theorem forward (positive : 0 < p) (margin : Below q) : PromisePower q p d := by
  obtain ⟨m,H,hm,eq⟩ := margin
  refine ⟨3^(4*m*d),H+1,?_⟩
  intro h size s I D F f budget good G
  obtain ⟨T,cost,err⟩ := upper (by omega) hm (eq h (by omega)) d budget good G
  have scale := Nat.mul_le_mul_right (Fintype.card (Input I)) (show 1 ≤ p from positive)
  rw [one_mul] at scale
  exact ⟨T,cost,err.trans scale⟩

theorem joint (power : PromisePower q p d) : JointPower q p d := by
  obtain ⟨a,H,rule⟩ := power
  refine ⟨a,H,?_⟩
  intro h size s I D F f budget good G
  obtain ⟨T,cost,err⟩ := rule h size s I f budget good G
  exact ⟨T,cost.trans (Nat.pow_le_pow_left (le_max_left _ _) _),err⟩

theorem reverse (precise : 2*p < d) (power : JointPower q p d) : Below q := by
  obtain ⟨a,H,rule⟩ := power
  obtain ⟨M,L,low,_,gap⟩ := lower d a
  refine ⟨M,H+L+2,by omega,?_⟩
  intro h large
  by_contra bad
  have big : 2 ≤ h := by omega
  have high : L ≤ h*h := le_trans (show L ≤ h by omega) (Nat.le_mul_self _)
  obtain ⟨n,_,oracle,_,yes,hard⟩ := gap h (q h) big high (le_of_not_ge bad)
  let J := RowPair.Space (h*h) (q h)
  obtain ⟨T,cost,error⟩ := rule h (by omega) (2*(h*h)) J (family big (q h))
    oracle yes (fun _ => false)
  have size : max (2*(h*h)) (max (Fintype.card J) (h*h)) = 2*(h*h) := by
    rw [max_eq_right n,max_eq_left (by omega)]
  rw [size] at cost
  apply not_lt_of_ge cost
  apply hard
  have a := Nat.mul_le_mul_right (Fintype.card (Input J)) (show 2*p+1 ≤ d by omega)
  linarith only [a,error]

theorem threshold (q : ℕ → ℕ) (p d : ℕ) (positive : 0 < p) (precise : 2*p < d) :
    (Below q ↔ PromisePower q p d) ∧ (Below q ↔ JointPower q p d) :=
  ⟨⟨forward positive,fun h => reverse precise (joint h)⟩,
   ⟨fun h => joint (forward positive h),reverse precise⟩⟩

end Direct.FairGrid
