import Direct.RepeatCutLong

/-!
# Error bound from a cache covering a discrepancy sample

Discard rows longer than L and search on every pair of opposite signs
from the remaining rows. The output tree depends only on the cache and
the numerical parameters. It never evaluates the hidden tree.
-/

open Finset UniformBarrier Direct.Repetition.Pivot
namespace Direct.Repetition.Cut

variable {I R J : Type} [LinearOrder I] {M : R → Finset I}
  {sign : R → Bool} {D : Finset R} {t : DT I} {r k e : ℕ}

def shortRows (M : R → Finset I) (sign : R → Bool) (D : Finset R) (L : ℕ) (b : Bool) :=
  D.filter fun a => sign a = b ∧ (M a).card ≤ L

def Forcing (M : R → Finset I) (sign : R → Bool) (D : Finset R) (t : DT I) : Prop :=
  ∀ a ∈ D, ∀ x, Agrees (M a) x (fun _ => sign a) → t.run x = sign a

theorem clipped_lists (force : Forcing M sign D t) (cap : ∀ i, occurs i t ≤ r) (L : ℕ) :
    Lists M M (shortRows M sign D L true) (shortRows M sign D L false) t r L := by
  refine ⟨?_,?_,cap,fun _ h => (mem_filter.mp h).2.2,fun _ h => (mem_filter.mp h).2.2⟩
  · intro a h x m
    obtain ⟨ha,s,_⟩ := mem_filter.mp h
    exact (force a ha x (by simpa [Agrees,s] using m)).trans s
  · intro a h x m
    obtain ⟨ha,s,_⟩ := mem_filter.mp h
    exact (force a ha x (by simpa [Agrees,s] using m)).trans s

variable [Fintype I]

def train (M : R → Finset I) (sign : R → Bool) (D : Finset R) (L k n : ℕ) : DT I :=
  learn M M (shortRows M sign D L true) (shortRows M sign D L false) k n

theorem long_witness (force : Forcing M sign D t) {x : Input I}
    (hit : ∃ a ∈ D, Agrees (M a) x (fun _ => sign a)) (L : ℕ)
    (miss : x ∈ missed M M (shortRows M sign D L true) (shortRows M sign D L false) t) :
    ∃ a ∈ D.filter (fun a => L < (M a).card), Agrees (M a) x (fun _ => sign a) := by
  classical
  obtain ⟨a,ha,w⟩ := hit
  refine ⟨a,mem_filter.mpr ⟨ha,?_⟩,w⟩
  by_contra! small
  apply (mem_filter.mp miss).2
  rw [force a ha x w]
  cases s : sign a
  · exact ⟨a,mem_filter.mpr ⟨ha,s,small⟩,by simpa [Agrees,s] using w⟩
  · exact ⟨a,mem_filter.mpr ⟨ha,s,small⟩,by simpa [Agrees,s] using w⟩

variable [Fintype J] [Nonempty J] {Q : J → Input I}

/-- The three terms pay for discarded rows, the sample discrepancy
on unmarked errors, and the remaining marked paths, respectively.
This statement assumes a sample and its covering cache as inputs. -/
theorem training_bound (force : Forcing M sign D t) (cap : ∀ i, occurs i t ≤ r)
    (acc : Accurate Q e) (cover : ∀ j, ∃ a ∈ D, Agrees (M a) (Q j) (fun _ => sign a))
    (L : ℕ) (pos : 0 < k) (enough : 4*(r*L) ≤ 2^k) (n : ℕ) :
    let o := train M sign D L k n
    let H := n*(k+k)
    let τ := (e : ℚ) / ((Fintype.card (Input I) : ℚ) * Fintype.card J)
    let long := D.filter fun a => L < (M a).card
    let m := (shortRows M sign D L true).card * (shortRows M sign D L false).card
    Fresh o blank ∧ depth o ≤ H ∧ o.leaves ≤ 2^H ∧
      ((errors t o).card : ℚ) / Fintype.card (Input I) ≤
        (long.card : ℚ) * (1 / 2^(L+1) + τ) + (2^H * t.leaves) * τ + m / 2^(n*k) := by
  have data := clipped_lists force cap L
  obtain ⟨fresh,d,leaves,_⟩ := trials_bound data pos enough n
  have loss := sample_error data pos enough n acc
  have omitRows := sample_long (L := L+1) acc (D.filter fun a => L < (M a).card)
    M (fun a _ => sign a) (missed M M (shortRows M sign D L true) (shortRows M sign D L false) t)
    (fun _ h => (mem_filter.mp h).2) (fun j => long_witness force (cover j) L)
  refine ⟨fresh,d,leaves,?_⟩
  rw [Nat.cast_mul]
  exact loss.trans (add_le_add (add_le_add omitRows le_rfl) le_rfl)

end Direct.Repetition.Cut
