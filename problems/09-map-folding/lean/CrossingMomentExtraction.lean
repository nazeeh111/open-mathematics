import Std

namespace MapFolding.CrossingMomentExtraction

/-- A histogram may store one row per order, or aggregate equal scores. -/
abbrev Histogram := List (Nat × Nat)

def integral (f : Nat → Nat) : Histogram → Nat
  | [] => 0
  | (x,w)::tail => w * f x + integral f tail

def massAtZero (h : Histogram) := integral (fun x => if x = 0 then 1 else 0) h

def square (q : Nat → Int) (x : Nat) := (q x).natAbs ^ 2

/-- Exact stopping criterion, including an empty histogram and zero-weight rows. -/
theorem shifted_zero_iff (h : Histogram) (q : Nat → Int) :
    integral (fun x => x * square q x) h = 0 ↔
      ∀ x w, (x,w) ∈ h → 0 < x → 0 < w → q x = 0 := by
  induction h with
  | nil => simp [integral]
  | cons entry tail ih =>
    rcases entry with ⟨x,w⟩
    change w * (x * square q x) + integral _ tail = 0 ↔ _
    constructor
    · intro hz y v mem yp vp
      have head : w * (x * square q x) = 0 := by omega
      have rest : integral (fun x => x * square q x) tail = 0 := by omega
      rcases List.mem_cons.mp mem with eq | later
      · cases eq
        simpa [square, Nat.pow_succ, Nat.mul_eq_zero, Int.natAbs_eq_zero, Nat.ne_of_gt yp, Nat.ne_of_gt vp] using head
      · exact ih.mp rest y v later yp vp
    · intro vanishes
      have rest := ih.mpr (fun y v mem => vanishes y v (List.mem_cons_of_mem _ mem))
      by_cases xp : x=0
      · simp [xp,rest]
      by_cases wp : w=0
      · simp [wp,rest]
      have key := vanishes x w (by simp) (Nat.pos_of_ne_zero xp) (Nat.pos_of_ne_zero wp)
      rw [rest]
      simp [square,key]

theorem extract (h : Histogram) (q : Nat → Int)
    (stop : integral (fun x => x * square q x) h = 0) :
    integral (square q) h = massAtZero h * square q 0 := by
  induction h with
  | nil => simp [integral,massAtZero]
  | cons entry tail ih =>
    rcases entry with ⟨x,w⟩
    change w * (x * square q x) + integral _ tail = 0 at stop
    have rest : integral (fun x => x * square q x) tail = 0 := by omega
    change w * square q x + integral _ tail =
      (w * (if x = 0 then 1 else 0) + massAtZero tail) * square q 0
    rw [ih rest,Nat.add_mul]
    by_cases hx : x=0
    · simp [hx]
    by_cases hw : w=0
    · simp [hw]
    have key := (shifted_zero_iff ((x,w)::tail) q).mp stop x w (by simp)
      (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hw)
    simp [hx,square,key]

theorem positive_iff (h : Histogram) (q : Nat → Int) (nonzero : q 0 ≠ 0)
    (stop : integral (fun x => x * square q x) h = 0) :
    0 < integral (square q) h ↔ 0 < massAtZero h := by
  rw [extract h q stop]
  have pos : 0 < square q 0 := Nat.pos_of_ne_zero (by simp [square, Nat.pow_succ, Nat.mul_eq_zero, Int.natAbs_eq_zero,nonzero])
  exact ⟨fun hp => Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
    fun hp => Nat.mul_pos hp pos⟩

end MapFolding.CrossingMomentExtraction
