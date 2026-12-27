import Direct.RelayScript
import Direct.RelayProduct

/-! No names or coloring of upper positions are needed for a forcing path. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {r : ℕ}
   {t : Test I} {x : I → Bool} {b : I → Bool}

theorem length_eq (fresh : ((transcript t x).filter b).Nodup) :
    (answers b t x).length = ((t.seen x).filter fun i => b i = true).card := by
  rw [answers,List.length_map,← List.toFinset_card_of_nodup fresh]
  congr 1
  ext i
  rw [← record]
  simp

theorem reachable (C y : I → Bool)
    (same : ∀ i, b i = false → x i = y i)
    (fresh : ((transcript t x).filter b).Nodup)
    (few : ((t.seen x).filter fun i => b i = true).card ≤ r) :
    ∃ a : List Bool, a.length = r ∧
      play b C t y a = (transcript t x,t.run x,t.toll C x) := by
  let k := r - (answers b t x).length
  refine ⟨answers b t x ++ List.replicate k false,?_,script b C t x y same _⟩
  rw [List.length_append,List.length_replicate]
  unfold k
  rw [length_eq fresh]
  omega

/-- A single chronological family of length-r binary strings works
for any names and any order of the upper positions on the path. -/
theorem reproduce {w : I → ℕ} {S : Finset I} {V a : ℕ}
    (C y : I → Bool)
    (same : ∀ i, w i ≤ a → x i = y i)
    (fresh : ((transcript t x).filter fun i => decide (a < w i)).Nodup)
    (pos : ∀ i, 0 < w i) (small : V ≤ a * ∏ i ∈ S, w i)
    (cost : (∏ i ∈ t.seen x, w i) ≤ V) (big : ∀ i ∈ S, a < w i)
    (asked : S ⊆ t.seen x) (few : S.card ≤ r) :
    ∃ z : List Bool, z.length = r ∧
      play (fun i => decide (a < w i)) C t y z =
        (transcript t x,t.run x,t.toll C x) := by
  apply reachable C y _ fresh
  · have eq := single_set pos small asked cost big
    have u : (upper w (t.seen x) a).card ≤ r := by rw [eq]; exact few
    simpa [upper] using u
  intro i e
  exact same i (by simpa using e)

end Direct.Relay
