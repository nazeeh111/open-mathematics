import Barrier.Clones
import Barrier.Reduction

open Finset
open scoped BigOperators

namespace UniformBarrier.Game

set_option synthInstance.maxSize 4096

variable {V E Y C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C] (G : Game V E Y)

/-- The Lean layout includes all ordered pairs of slots as raw
coordinates. Only ordered representatives of pairs in a common
cluster are used. This upper bound counts the unused ones too. -/
def rawCap (k q h m B b : ℕ) : ℕ :=
  k*q^h*(8*b) + ((m*4^q)*B + (k*q^h*2^b)^2)

omit [DecidableEq E] in
theorem dimension [Inhabited Y] {k h : ℕ} (group : V → C)
    (groups : Fintype.card C ≤ k)
    (size : ∀ c, (univ.filter fun v => group v = c).card ≤ h)
    (B b : ℕ) :
    Fintype.card (G.Raw group B b) ≤ rawCap k (Fintype.card Y) h (Fintype.card E) B b := by
  have rows := (rows_bound (Y := Y) group size).trans (Nat.mul_le_mul_right _ groups)
  have slots := Nat.mul_le_mul_right (2^b) rows
  simp only [Raw, rawCap, Wire, Layout.Aux, Slot, Block, Color, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, sq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ rows)
    (Nat.add_le_add (Nat.mul_le_mul_right B G.terms_bound) (Nat.mul_le_mul slots slots))

/-- The learning and testing promise in integer form. Both implications
concern the same public Boolean function. -/
def TreeGap (negative : Prop) (r n : ℕ) (g : Input (Fin n) → Bool) : Prop :=
  2 * (univ.filter fun x => g x = true).card = 2^n ∧
  (G.Solved → ∃ H : Tree (Fin n), H.leaves ≤ n ∧ ∀ x, H.run x = g x) ∧
  (negative → ∀ H : Tree (Fin n), H.leaves ≤ n^r →
    256*2^n < n * (univ.filter fun x => (H.run x != g x) = true).card)

/-- The same encoding has to work on every instance meeting the public
incidence cap. Its only argument is the sampled game. -/
def Encodes {m k n : ℕ} (group : V → Fin k) (T r d : ℕ)
    (make : Game V (Fin m) Y → Input (Fin n) → Bool) : Prop :=
  ∀ I : Game V (Fin m) Y, (∀ c, (I.agenda group c).card ≤ d) →
    I.TreeGap (I.Low T) r n (make I)

/-- A fixed partition and encoding meeting both learning promises on
all but at most a twelfth of the ideal draws. -/
def Supplies (k h m t T r n : ℕ) : Prop :=
  0 < Fintype.card (Fin m → G.Draw) ∧
    ∃ (group : G.Clone → Fin k) (make : Game G.Clone (Fin m) Y → Input (Fin n) → Bool)
      (bad : Finset (Fin m → G.Draw)),
      (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
      Encodes group T r (16*t*h) make ∧
      12 * bad.card ≤ Fintype.card (Fin m → G.Draw) ∧
      ∀ x ∉ bad, (∀ c, ((G.sample x).agenda group c).card ≤ 16*t*h) ∧
        G.TreeGap (G.Tiny T) r n (make (G.sample x))

/-- Finite reduction with an ideal sample. The exceptional set has mass
at most 1/12. This theorem does not use an asymptotic hypothesis or a
complexity conjecture. Parameters t and u define the sample size in
the two applications of the moment bound. -/
theorem sampled_gap [Inhabited Y] {k h K T m t u b B l p W D n r : ℕ}
    (nv : 0 < Fintype.card V) (me : 0 < Fintype.card E)
    (mp : 0 < m) (ht : 0 < T) (pl : 0 < l) (pb : 0 < b)
    (group_space : 3*Fintype.card V ≤ k*h)
    (loads : m = Fintype.card V*4*t) (values : m = (32*T^2)*4*u)
    (gc : 24*k ≤ 2^(h*t)) (vc : 24*(Fintype.card Y)^(3*Fintype.card V) ≤ 2^u)
    (budget : 8*K*(16*t*h) ≤ m*T)
    (capacity : k * (Fintype.card Y)^h * 2^b ≤ p*B)
    (rare : 2 * (m * 4^Fintype.card Y) ≤ 2^B)
    (room : (16*t*h)*4^Fintype.card Y ≤ 2^b*l)
    (width : (8*b+B)*(2*Fintype.card Y^h)+B ≤ W)
    (mark : D ≤ K*b) (cost : 8*D*l ≤ m)
    (allow : 4*D*((16*t*h)*4^Fintype.card Y) ≤ m*h)
    (space : rawCap k (Fintype.card Y) h m B b + 1 ≤ n)
    (fit : 2 * (2^(8*b*k+k) * (1+W*(1+2*Fintype.card Y^h*2^(8*b))^h)^(p*l)) ≤ n)
    (clock : 4*n^r ≤ 2^D) (precision : 256*4*2^W < n) :
    G.Supplies k h m t T r n := by
  have gp := (G.clone_count me).trans group_space
  obtain ⟨group, size⟩ := Layout.clusters h gp
  have build : ∀ I : Game G.Clone (Fin m) Y, ∃ g : Input (Fin n) → Bool,
      (∀ c, (I.agenda group c).card ≤ 16*t*h) → I.TreeGap (I.Low T) r n g := by
    intro I
    by_cases cap : ∀ c, (I.agenda group c).card ≤ 16*t*h
    case neg => exact ⟨fun _ => false, fun h => (cap h).elim⟩
    have dim := I.dimension group (Fintype.card_fin k).le size B b
    rw [Fintype.card_fin] at dim
    have free := (Nat.add_le_add_right dim 1).trans space
    obtain ⟨g,bal,up,down⟩ := I.balanced_gap group (k := k) (K := K) (slack := 256)
      (T := T) (Fintype.card_fin k).le size cap (by simpa using mp) ht pl pb
      (by simpa using budget) capacity (by simpa using rare) room width mark
      (by simpa using cost) (by simpa using allow) free fit clock precision
    exact ⟨g, fun _ => ⟨bal,up,down⟩⟩
  choose make good using build
  obtain ⟨bad, small, onGood⟩ := G.sample_good group ht nv me size loads values
    (by simpa using gc) vc
  refine ⟨?_,group,make,bad,size,good,small,?_⟩
  · rw [Fintype.card_fun]
    exact Nat.pow_pos (G.draw_pos me)
  intro x hx
  obtain ⟨cap, yes, no⟩ := onGood x hx
  obtain ⟨bal, up, down⟩ := good (G.sample x) cap
  exact ⟨cap, bal, fun sat => up (yes sat), fun low => down (no low)⟩

end UniformBarrier.Game
