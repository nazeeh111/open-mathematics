import CutDemand

namespace DiskOrder
open PeelParity CutDemand

variable {V E : Type}

/-- The order of the labels in a star need not agree with the direction
    assigned to each edge. -/
inductive Walk (G : Map V E) : V → V → List E → Prop where
  | nil {u} : Walk G u u []
  | step {u v w e L}
      (edge : G.ends e = (u, v) ∨ G.ends e = (v, u)) (tail : Walk G v w L) :
      Walk G u w (e :: L)

theorem walk_parity (G : Map V E) {u v : V} {L : List E} (path : Walk G u v L)
    (χ : V → Bool) : bitSum (cross G χ) L = (χ u != χ v) := by
  induction path with
  | nil => simp [bitSum]
  | @step a b c e L link _ ih =>
    simp only [bitSum, ih]
    rw [show cross G χ e = (χ a != χ b) by
      unfold cross
      rcases link with h | h <;> simp only [h] <;> cases χ a <;> cases χ b <;> rfl]
    cases χ a <;> cases χ b <;> cases χ c <;> rfl

private theorem permute (f : E → Bool) {L K : List E} (h : L.Perm K) :
    bitSum f L = bitSum f K := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [bitSum, ih]
  | swap a b tail =>
    simp only [bitSum]
    cases f a <;> cases f b <;> cases bitSum f tail <;> rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem restrict (s f : E → Bool) (L : List E) :
    bitSum (fun e => s e && f e) L = bitSum f (L.filter s) := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    cases h : s i <;> simp [bitSum, List.filter, h, ih]

/-- An interior vertex contributes a closed walk in the weak dual.
    This hypothesis gives just an incidence table with a cyclic ordering. -/
def Rotation (G : Map V E) (s : E → Bool) :=
  ∃ v L, (G.edges.filter s).Perm L ∧ Walk G v v L

theorem even_rotation (G : Map V E) {s : E → Bool} (rot : Rotation G s) :
    Even G s := by
  obtain ⟨v, L, h, hw⟩ := rot
  intro χ
  unfold cut
  rw [restrict, permute _ h, walk_parity G hw]
  simp

/-- Primal endpoints numbered in deletion order. Rim numbers are
    greater than or equal to the number n of interior vertices. -/
structure Label (E : Type) where
  first : E → Nat
  last : E → Nat
  ordered : ∀ e, first e < last e

def star (A : Label E) (k : Nat) (e : E) :=
  decide (A.first e = k ∨ A.last e = k)

def pending (A : Label E) (r : E → Bool) (k : Nat) (e : E) :=
  r e && decide (k ≤ A.first e)

/-- The predicate r marks the edges retained when testing degrees.
    The entire star, including any ignored edges, is used for rotations. -/
structure Order (G : Map V E) (A : Label E) (n : Nat) (r : E → Bool) : Prop where
  noChord : ∀ e ∈ G.edges, r e = true → A.first e < n
  rotations : ∀ k, k < n → Rotation G (star A k)
  small : ∀ k, k < n →
    (G.edges.filter (fun e => r e && decide (A.first e = k))).length ≤ 3

theorem layers (G : Map V E) (A : Label E) {n : Nat} {r : E → Bool}
    (h : Order G A n r) : Covers G r := by
  suffices all : ∀ (d k : Nat), k+d = n → Covers G (pending A r k) by
    have start : pending A r 0 = r := by
      funext e
      simp [pending]
    rw [← start]
    exact all n 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro k eq
    apply Covers.done
    intro e he
    cases hr : r e with
    | false => simp [pending, hr]
    | true =>
      have lt := h.noChord e he hr
      have no : ¬ k ≤ A.first e := by omega
      simp [pending, hr, no]
  | succ d ih =>
    intro k eq
    have lt : k < n := by omega
    apply Covers.step (star A k) (even_rotation G (h.rotations k lt))
    · have same :
          (fun e => pending A r k e && star A k e) =
            (fun e => r e && decide (A.first e = k)) := by
        funext e
        have hlt := A.ordered e
        rcases Nat.lt_trichotomy (A.first e) k with hl | he | hg
        · have h₀ : ¬ k ≤ A.first e := by omega
          have h₁ : ¬ k+1 ≤ A.first e := by omega
          simp [pending, star, h₀, h₁, Nat.ne_of_lt hl]
        · simp [pending, star, he]
        · have h₀ : k ≤ A.first e := by omega
          have h₁ : k+1 ≤ A.first e := by omega
          have h₂ : A.last e ≠ k := by omega
          simp [pending, star, h₀, h₁, Nat.ne_of_gt hg, h₂]
      rw [same]
      exact h.small k lt
    · have same :
          (fun e => pending A r k e && !(star A k e)) = pending A r (k+1) := by
        funext e
        have hlt := A.ordered e
        rcases Nat.lt_trichotomy (A.first e) k with hl | he | hg
        · have h₀ : ¬ k ≤ A.first e := by omega
          have h₁ : ¬ k+1 ≤ A.first e := by omega
          simp [pending, star, h₀, h₁, Nat.ne_of_lt hl]
        · simp [pending, star, he]
        · have h₀ : k ≤ A.first e := by omega
          have h₁ : k+1 ≤ A.first e := by omega
          have h₂ : A.last e ≠ k := by omega
          simp [pending, star, h₀, h₁, Nat.ne_of_gt hg, h₂]
      rw [same]
      exact ih (k+1) (by omega)

theorem all_pairs (G : Map V E) (A : Label E) (n : Nat)
    (nd : G.edges.Nodup) (conn : Connected G (fun _ => true))
    (h : Order G A n (fun _ => true)) (pairs : List (V × V)) :
    ∃ g, Connected G g ∧ ∀ χ, cut G g χ = demand pairs χ :=
  collapsible G nd conn (layers G A h) pairs

theorem trail_parity [DecidableEq E] (G : Map V E) (A : Label E) (n : Nat)
    (nd : G.edges.Nodup) (conn : Connected G (fun _ => true))
    (e d : E) (he : e ∈ G.edges) (hd : d ∈ G.edges)
    (h : Order G A n (fun i => decide (i ≠ e ∧ i ≠ d))) :
    ∃ (g : E → Bool) (u v : V), Connected G g ∧ g e = true ∧ g d = true ∧
      ∀ χ, cut G g χ = (χ u != χ v) := by
  obtain ⟨g, u, v, hc, h₁, h₂, _, _, par⟩ := two_edges G nd conn e d he hd (layers G A h)
  exact ⟨g, u, v, hc, h₁, h₂, par⟩

#print axioms walk_parity
#print axioms even_rotation
#print axioms layers
#print axioms all_pairs
#print axioms trail_parity
end DiskOrder
