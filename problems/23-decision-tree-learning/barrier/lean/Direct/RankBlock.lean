import Direct.ParitySpace
import Direct.Rare

/-! Probability of losing more than half the rank on any fixed
message space. A second union bound will make the space adaptive. -/
open Finset Direct.Coding Direct.Windows
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity
variable {m N d t J h g : ℕ}

theorem Distant.restrict {E : Hom m N} (dist : Distant E)
    (B : Hom d m) (inj : Function.Injective B) : Distant (E.comp B) :=
  fun x e => dist (B x) (fun zero => e (inj (zero.trans B.map_zero.symm)))

def low (B : Hom d N) (z : Block N J h) :=
  2*Module.finrank Bit (LinearMap.range ((measure z).comp B)) < d

def hides (B : Hom d N) (V : Hom t d) (z : Block N J h) :=
  Function.Injective V ∧ ∀ x, measure z (B (V x)) = 0

theorem hides_bound {B : Hom d N} (dist : Distant B)
    (V : Hom t d) (pos : 0 < t) (cap : t ≤ J) (h : ℕ) :
    Rare (hides (J := J) (h := h) B V) (t*(4*h)) := by
  by_cases inj : Function.Injective V
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (silence _ (dist.restrict V inj) pos cap h)
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2⟩
  unfold Rare mass hides
  simp [inj]

theorem deficit {B : Hom d N} (dist : Distant B) (pos : 0 < d)
    (cap : d ≤ J) (fit : J ≤ h) : Rare (low (J := J) (h := h) B) (h*d) := by
  let t := (d+1)/2
  have e : 0 < t ∧ t ≤ d ∧ d ≤ 2*t := by unfold t; omega
  have ord : h*d+t*d ≤ t*(4*h) := by
    have le := Nat.mul_le_mul_right d (e.2.1.trans (cap.trans fit))
    have lim := Nat.mul_le_mul_left h e.2.2
    linarith only [le,lim]
  letI := homFin t d
  refine Rare.any (J := Hom t d) (c := t*d) (fun V => hides B V) ?_ ?_ ?_
  · intro z hz
    exact narrow hz
  · exact (maps_card t d).le
  intro V
  exact (hides_bound dist V e.1 (e.2.1.trans cap) h).weaken ord (fun _ b => b)

abbrev Family (N J h g : ℕ) := Fin (2*g) → Block N J h

def lose (B : Hom d N) (z : Family N J h g) :=
  g ≤ (univ.filter fun i => low B (z i)).card

def together (B : Hom d N) (S : Finset (Fin (2*g))) (z : Family N J h g) :=
  S.card = g ∧ ∀ i ∈ S, low B (z i)

variable [NeZero N]

theorem many_deficits {B : Hom d N} (dist : Distant B) (pos : 0 < d)
    (cap : d ≤ J) (fit : J ≤ h) (S : Finset (Fin (2*g))) :
    Rare (together (J := J) (h := h) B S) (h*d*g) := by
  have per : Rare (low (J := J) (h := h) B) (h*d) := deficit dist pos cap fit
  by_cases size : S.card = g
  · let F := together (J := J) (h := h) B S
    let Y := univ.filter (low (J := J) (h := h) B)
    have bound := Count.fraction (Equiv.refl (Family N J h g))
      (univ.filter F) S (fun _ => Y) (A := 1) (D := 2^(h*d)) (by positivity)
      (fun _ _ => by rw [one_mul]; exact per)
      (fun _ hz i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2 i hi⟩)
    rw [size,← pow_mul,one_pow,one_mul] at bound
    exact bound
  unfold Rare mass together
  simp [size]

theorem family_bound {B : Hom d N} (dist : Distant B) (pos : 0 < d)
    (cap : d ≤ J) (fit : J ≤ h) {u : ℕ} (budget : u+2*g ≤ h*d*g) :
    Rare (lose (J := J) (h := h) (g := g) B) u := by
  refine Rare.any (c := 2*g) (J := Finset (Fin (2*g))) (fun S => together B S)
    ?_ ?_ (fun S => (many_deficits dist pos cap fit S).weaken budget (fun _ b => b))
  · intro z hz
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq hz
    exact ⟨S,size,fun _ p => (mem_filter.mp (sub p)).2⟩
  simp [Fintype.card_finset]

end Direct.Parity
