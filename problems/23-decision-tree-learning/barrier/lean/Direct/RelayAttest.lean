import Direct.RelayFull
import Direct.RelayTicket
import Direct.RelayRun

/-! Coupling chronological enumeration with the full support test. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {A J S D : Finset I}
  {V P s q r N : ℕ} {w : I → ℕ} {x : I → Bool} {t : Test I}

/-- The single-cut estimate and chronological enumeration together. -/
theorem hit_script (C y : I → Bool)
    (same : ∀ i, w i ≤ 2^q → x i = y i)
    (fresh : ((transcript t x).filter fun i => decide (2^q < w i)).Nodup)
    (pos : ∀ i, 0 < w i) (few : S.card ≤ r)
    (large : V ≤ 2^q * ∏ i ∈ S, w i) (cap : (∏ i ∈ t.seen x, w i) ≤ V)
    (used : upper w S (2^q) ⊆ t.seen x) :
    ∃ a : List Bool, a.length = r ∧
      play (fun i => decide (2^q < w i)) C t y a =
        (transcript t x,t.run x,t.toll C x) := by
  apply reachable C y _ fresh
  · simpa [upper] using enough pos few large cap used
  intro i e
  exact same i (by simpa using e)

theorem exact_support {f : (I → Bool) → ℤ} {X : Finset (I → Bool)}
    (s : depends f S) (h : ∃ y, face S.toList f y ≠ 0)
    (n : 1 ≤ N) (early : (2^((r+1)*q))^N < V)
    (accepted : V ≤ 2^((r+1)*q) * (∏ i ∈ J, w i))
    (words : ∀ K ⊆ S, substantial N V (∏ i ∈ K, w i) → covers X (S \ K)) :
    (∃ z ∈ X, face J.toList f z ≠ 0 ∧
      ∀ y ∈ X, face J.toList f y = face J.toList f z) ↔ J = S :=
  exact_test (full_response s h)
    (fun sub => exteriors n accepted early sub words)

end Direct.Relay
