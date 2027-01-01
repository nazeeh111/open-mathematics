import ThreeSquares
import Normalize
import Mathlib.Tactic.Ring

/-!
An explicit list of rectangular grids leaving room for a prescribed box.
Each step adds five grids around the previous panel. Empty grids are
permitted, as in `GridCertificate`.
-/

namespace PalletLoading.Shells
open Lines Grids Samples

variable {W H a b E B T x y : ℕ} {z r : Box} {L : List Box}

def move (x y : ℕ) (r : Box) : Box := ⟨r.x + x, r.y + y, r.w, r.h⟩

def rim (W H b E B T : ℕ) : List Box :=
  [⟨0, 0, b, B+H+T⟩, ⟨b+(W+E), 0, b, B+H+T⟩,
   ⟨b+W, B, E, H⟩, ⟨b, 0, W+E, B⟩, ⟨b, B+H, W+E, T⟩]

/-- These are conditions on physical grids and the one remaining hole. -/
structure Panel (W H a b : ℕ) (z : Box) (L : List Box) : Prop where
  hole : Within W H z
  inside : ∀ p ∈ L, Within W H p
  align : ∀ p ∈ L, Aligned a b p
  clear : ∀ p ∈ L, Apart p z
  disjoint : L.Pairwise Apart
  area : (L.map Weight).sum + Weight z = W*H

private theorem moved_apart {p q : Box} (h : Apart p q) :
    Apart (move x y p) (move x y q) := by
  simp only [Apart, move] at *
  omega

private theorem moved_fits (h : Within W H z) :
    Within (b+(W+E)+b) (B+H+T) (move b B z) := by
  simp only [Within, move] at *
  omega

private theorem rim_apart (p : Box) (hp : p ∈ rim W H b E B T)
    (h : Within W H z) : Apart p (move b B z) := by
  simp only [rim, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Within, move, Apart] at * <;> omega

private theorem rim_fits (p : Box) (hp : p ∈ rim W H b E B T) :
    Within (b+(W+E)+b) (B+H+T) p := by
  simp only [rim, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp only [Within] <;> omega

private theorem rim_disjoint (W H b E B T : ℕ) :
    (rim W H b E B T).Pairwise Apart := by
  simp [rim, Apart]
  omega

private theorem rim_align (ha : a ∣ W+E) (hh : a ∣ H) (he : b ∣ E)
    (hb : b ∣ B) (ht : b ∣ T) (hd : a ∣ B+H+T)
    (p : Box) (hp : p ∈ rim W H b E B T) : Aligned a b p := by
  simp only [rim, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨dvd_refl b, hd⟩
  · exact Or.inr ⟨dvd_refl b, hd⟩
  · exact Or.inr ⟨he, hh⟩
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inl ⟨ha, ht⟩

private theorem moved_weight (L : List Box) (x y : ℕ) :
    ((L.map (move x y)).map Weight).sum = (L.map Weight).sum := by
  rw [List.map_map]
  rfl

theorem Panel.wrap (old : Panel W H a b z L)
    (ha : a ∣ W+E) (hh : a ∣ H) (he : b ∣ E)
    (hb : b ∣ B) (ht : b ∣ T) (hd : a ∣ B+H+T) :
    Panel (b+(W+E)+b) (B+H+T) a b (move b B z)
      (rim W H b E B T ++ L.map (move b B)) := by
  refine ⟨moved_fits old.hole, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with q|q
    · exact rim_fits p q
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp q
    exact moved_fits (old.inside u hu)
  · intro p hp
    rcases List.mem_append.mp hp with q|q
    · exact rim_align ha hh he hb ht hd p q
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp q
    exact old.align u hu
  · intro p hp
    rcases List.mem_append.mp hp with q|q
    · exact rim_apart p q old.hole
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp q
    exact moved_apart (old.clear u hu)
  · refine List.pairwise_append.mpr ⟨rim_disjoint _ _ _ _ _ _, ?_, ?_⟩
    · exact old.disjoint.map (move b B) (fun _ _ h => moved_apart h)
    · intro p hp q hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      exact rim_apart p hp (old.inside u hu)
  · rw [List.map_append, List.sum_append, moved_weight, Nat.add_assoc,
      show Weight (move b B z) = Weight z from rfl, old.area]
    simp only [rim, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Weight]
    ring

end PalletLoading.Shells
