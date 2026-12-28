import Direct.FairReal

/-!
Theorem 8.1 for both rational and arbitrary real error in (0, 1/2).
The integer form of the first condition says that eventually
q(h)/h² ≤ 1/2 − 1/(4M) for one positive integer M.
-/
open UniformBarrier Finset
noncomputable section
namespace CheckThreshold
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 8000

abbrev Position (h : ℕ) := Fin h × Fin h
abbrev Edge (h : ℕ) := {e : Position h × Position h // e.1.1 < e.2.1}
abbrev Graph (h : ℕ) := Edge h → Bool

def Yes {h : ℕ} (G : Graph h) (c : Fin h → Fin h) :=
  ∀ i j (u : i < j), G ⟨((i,c i),(j,c j)),u⟩ = true

def Local {h : ℕ} {I : Type} (f : Graph h → Input I → Bool) (budget : ℕ) :=
  ∀ x, ∃ Q : UniformBarrier.Tree (Edge h), Direct.Read.height Q ≤ budget ∧
     ∀ G, Q.run G = f G x

def Promise {h : ℕ} {I : Type} (f : Graph h → Input I → Bool) (s : ℕ) :=
  ∀ G c, Yes G c → ∃ T : UniformBarrier.Tree I, T.leaves ≤ s ∧ ∀ x, T.run x = f G x

def Small {I : Type} [DecidableEq I] [Fintype I] (f : Input I → Bool) (b p d : ℕ) :=
  ∃ T : UniformBarrier.Tree I, T.leaves ≤ b ∧
    d * (univ.filter fun x => T.run x ≠ f x).card ≤ p * Fintype.card (Input I)

def Works (q : ℕ → ℕ) (p d : ℕ) (cap : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∃ a H : ℕ, ∀ h ≥ H, ∀ s : ℕ, ∀ (I : Type) [DecidableEq I] [Fintype I],
    ∀ f : Graph h → Input I → Bool, Local f (q h) → Promise f s →
    ∀ G, Small (f G) (cap a s (Fintype.card I) (h*h)) p d

def Below (q : ℕ → ℕ) :=
  ∃ M H : ℕ, 0 < M ∧ ∀ h ≥ H, 4*M*q h+h*h ≤ 2*M*(h*h)

/-- The exponent comes before the graph size, leaf promise, number
of bits, choice of label rule and the graph to be approximated. -/
theorem threshold (q : ℕ → ℕ) (p d : ℕ) (positive : 0 < p) (precise : 2*p < d) :
    (Below q ↔ Works q p d (fun a s _ _ => s^a)) ∧
    (Below q ↔ Works q p d (fun a s n N => (max s (max n N))^a)) :=
  Direct.FairGrid.threshold q p d positive precise

def RealWorks (q : ℕ → ℕ) (ε : ℝ) (cap : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∃ a H : ℕ, ∀ h ≥ H, ∀ s : ℕ, ∀ (I : Type) [DecidableEq I] [Fintype I],
    ∀ f : Graph h → Input I → Bool, Local f (q h) → Promise f s →
    ∀ G, ∃ T : UniformBarrier.Tree I, T.leaves ≤ cap a s (Fintype.card I) (h*h) ∧
      ((univ.filter fun x => T.run x ≠ f G x).card : ℝ) ≤
        ε * (Fintype.card (Input I) : ℝ)

/-- The positive gap formulation also covers sequences with no limit. -/
def Margin (q : ℕ → ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℕ, ∀ h ≥ H, (q h : ℝ) ≤ (1/2-δ) * ((h*h : ℕ) : ℝ)

theorem real_threshold (q : ℕ → ℕ) (ε : ℝ) (pos : 0 < ε) (low : ε < 1/2) :
    (Margin q ↔ RealWorks q ε (fun a s _ _ => s^a)) ∧
    (Margin q ↔ RealWorks q ε (fun a s n N => (max s (max n N))^a)) :=
  Direct.FairGrid.RealError.classification q ε pos low

open Direct.RowPair

/-- The coordinates and the rule depend only on the row count and
the local budget. In particular they are independent of A and a.
For A ≥ 1 the accuracy condition says success probability ≥
1/2 + 1/(2A) on a uniform input. -/
abbrev Bits (h q : ℕ) := Space (h*h) q
abbrev rule {h : ℕ} (big : 2 ≤ h) (q : ℕ) : Graph h → Input (Bits h q) → Bool :=
  Direct.FairGrid.family big q

theorem single_family (A a : ℕ) :
    ∃ M L : ℕ, 2 ≤ M ∧ 2*M ≤ L ∧
    ∀ h q : ℕ, ∀ big : 2 ≤ h, L ≤ h*h → 2*M*(h*h) ≤ 4*M*q+h*h →
      Fintype.card (Bits h q) ≤ h*h ∧
      Fintype.card (Bits h q) ≤ 1+(h*h).log2^2 ∧
      Local (rule big q) q ∧
      (∀ G (x : Input (Coordinates (h*h) q)),
        rule big q G (Option.elim · false x) ≠ rule big q G (Option.elim · true x)) ∧
      Promise (rule big q) (2*(h*h)) ∧
      ∀ T : UniformBarrier.Tree (Bits h q),
        2*A*(univ.filter fun x => T.run x ≠ rule big q (fun _ => false) x).card +
          Fintype.card (Input (Bits h q)) ≤ A * Fintype.card (Input (Bits h q)) →
        (2*(h*h))^a < T.leaves :=
  Direct.FairGrid.lower A a

/-- Quantitative midpoint estimate for the very same rule. For A > 0,
log |T| ≥ log N · (9/8)^j / (10 A), with log N < 50·5^j. -/
theorem rate (h A : ℕ) (big : 2 ≤ h) (enough : 2^40 ≤ h*h) :
    let N := h*h
    let q := N/2
    ∃ j : ℕ, 0 < j ∧ N < 2^(50*5^j) ∧
    ∀ T : UniformBarrier.Tree (Bits h q),
      2*A*(univ.filter fun x => T.run x ≠ rule big q (fun _ => false) x).card +
        Fintype.card (Input (Bits h q)) ≤ A * Fintype.card (Input (Bits h q)) →
      N^(9^j) ≤ T.leaves^(10*A*8^j) := by
  refine ⟨top (h*h) (h*h/2) + 1, Nat.succ_pos _, sharp_level _ rfl,?_⟩
  intro T ok
  exact (midpoint_rate (h*h) A enough T ok).2

end CheckThreshold
