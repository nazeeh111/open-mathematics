import Comparison.RaceCredit
import Comparison.Increment

/-! The comparison splits may be chosen after seeing the two
currents. Both successors below use the very same split.
No conditioning on unobserved future offers is used. -/
namespace Prophet58.Race
open Set Encounter
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 6400

def sumAt (p f : Field) : Field
  | 0, _ => 0
  | _+1, 0 => 0
  | i+1, b+1 => f i b + mix (p i b) (sumAt p f i (b+1)) (sumAt p f (i+1) b)
termination_by i b => (i,b)

def paidAt (L : Law) (m : ℕ) (p : Field) : Field :=
  fun i b =>
    let d := choice L i b (p i b)
    Encounter.edge L i b (p i b) (takeMass m d) (passMass m d)

variable {k m i b : ℕ} {p y U : Field} {F : ℝ → ℝ} {t : Tree}

theorem recurses (p f : Field) : Recurses p (sumAt p f) f :=
  ⟨fun _ => by rw [sumAt],fun _ => by rw [sumAt],fun _ _ => by rw [sumAt]⟩

theorem Runs.labels (a : Runs p i b t) (g : ℝ → ℝ) :
    sumFee g t = sumAt p (fun j c => g (p j c)) i b := by
  induction a with
  | done | all => rw [sumFee,sumAt]
  | next _ _ f h => rw [sumAt,sumFee,f,h]

theorem Runs.payment (a : Runs p i b t) (L : Law) (m : ℕ) :
    bill L m t i b = sumAt p (paidAt L m p) i b := by
  induction a with
  | done | all => rw [bill,sumAt]
  | next _ _ f h =>
    rw [sumAt,bill,Nat.add_sub_cancel,Nat.add_sub_cancel,f,h]
    rfl

/-- Costs at a node depend on the outgoing masses of a take
and a pass, not just their ratio. -/
structure Covers (k m : ℕ) (y U : Field) : Prop where
  side : ∀ b < m+2, 0 ≤ U (k+1) b
  top : ∀ i < k+1, 0 ≤ U i (m+2)
  split : ∀ i < k+1, ∀ b < m+2, ∃ d ∈ Icc (0:ℝ) 1,
    takes y i b * ((b:ℝ)+1-takeMass m d) ≤ U i b - U i (b+1) ∧
    skips y i b * (passMass m d-b) ≤ U i b - U (i+1) b

theorem Covers.node (c : Covers k m y U) (h : Shape (k+1) (m+2) p)
    (g : Plan (k+1) (m+2) p y) (L : Law) (hi : i < k+1) (hb : b < m+2) :
    visits y i b * paidAt L m p i b ≤
      (U i b-U i (b+1))*(gain L (i+1) (b+1)-gain L i (b+1)) +
      (U i b-U (i+1) b)*(gain L (i+1) b-gain L (i+1) (b+1)) := by
  obtain ⟨d,hd,a,q⟩ := c.split i hi b hb
  obtain ⟨x,z⟩ := g.branches hi hb
  rw [x] at a
  rw [z] at q
  have dp := h.live _ hi _ hb
  have e := (winner L m i b (p:=p i b) ⟨dp.1.le,dp.2.le⟩ hd).2
  have o := between L (i+b) i (Encounter.ordered L (i+b) i)
  obtain ⟨u,v,w⟩ := step_gain L i b
  rw [← v,← u,← w] at o
  refine (mul_le_mul_of_nonneg_left e (g.mass hi hb).2.2).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr o.1))
    (mul_le_mul_of_nonneg_right q (sub_nonneg.mpr o.2)))
  unfold Encounter.edge
  ring

theorem Covers.settle (c : Covers k m y U) (h : Shape (k+1) (m+2) p)
    (g : Plan (k+1) (m+2) p y) (a : Runs p (k+1) (m+2) t) (L : Law) :
    bill L m t (k+1) (m+2) ≤ mean L * U 0 0 := by
  have hz (b : ℕ) : gain L 0 b = 0 := by
    have zero (i : ℕ) : online L i 0 = 0 := by cases i <;> rfl
    simp [gain,zero]
  have high (i : ℕ) : gain L (i+1) 0 = mean L := by
    rw [gain,Nat.add_zero,Nat.add_sub_cancel]
    exact full L i (i+1) (by omega)
  have grow (i : ℕ) (_ : i ≤ k) (b : ℕ) (_ : b < m+2) :
      gain L (i+1) (b+1) ≤ gain L (i+1) b ∧ gain L i (b+1) ≤ gain L (i+1) (b+1) := by
    obtain ⟨u,v,w⟩ := step_gain L i b
    rw [u,v,w]
    exact (between L (i+b) i (Encounter.ordered L (i+b) i)).symm
  rw [a.payment L m,← g.reward (recurses p (paidAt L m p))]
  have tot := reversed U (gain L) hz (fun i => (high i).trans (high 0).symm)
    (by rw [high]; exact L.positive.le) c.side c.top grow
  rw [high] at tot
  exact le_trans (box_le (fun i hi b hb => c.node h g L hi hb)) tot

#print axioms Covers.settle
end
end Prophet58.Race
