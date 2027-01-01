import Std

/-!
Counting components and bounding an open chain in the auxiliary matchings of three annuli.
A crossing from left to right shifts the lifted index by 0 or -1.
A return shifts by 0 or 1. Each intervening reflection shifts by -1 or 1.
The graph argument producing these components is in the paper.
-/

namespace BentLayers

def cost (g h : Nat) : Nat := 2 * min ((g + 2) / 3) ((h + 1) / 3) + 1

/-- The first index is the number of returns. -/
inductive Chain : Nat → Int → Prop where
  | start (f : Int) (hf : f = -1 ∨ f = 0) : Chain 0 f
  | extend {a : Nat} {x : Int} (old : Chain a x)
      (l b r f : Int) (hl : l = -1 ∨ l = 1) (hb : b = 0 ∨ b = 1)
      (hr : r = -1 ∨ r = 1) (hf : f = -1 ∨ f = 0) :
      Chain (a + 1) (x + l + b + r + f)

theorem reach {a : Nat} {d : Int} (w : Chain a d) :
    -3 * (a : Int) - 1 ≤ d ∧ d ≤ 3 * (a : Int) := by
  induction w with
  | start f hf => omega
  | extend old l b r f hl hb hr hf ih => omega

theorem rightmost (a : Nat) : Chain a (3 * (a : Int)) := by
  induction a with
  | zero => exact Chain.start _ (Or.inr rfl)
  | succ a ih =>
    have z := Chain.extend ih 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    rw [show 3 * ((a + 1 : Nat) : Int) = 3 * (a : Int) + 1 + 1 + 1 + 0 by omega]
    exact z

theorem leftmost (a : Nat) : Chain a (-3 * (a : Int) - 1) := by
  induction a with
  | zero => exact Chain.start _ (Or.inl rfl)
  | succ a ih =>
    have z := Chain.extend ih (-1) 0 (-1) (-1) (by decide) (by decide) (by decide) (by decide)
    rw [show -3 * ((a + 1 : Nat) : Int) - 1 = -3 * (a : Int) - 1 + -1 + 0 + -1 + -1 by omega]
    exact z

/-- A lifted displacement from [-1,u-1] to any translate of [r,r+v]. -/
def InWindows (u v m r : Nat) (d : Int) : Prop :=
  ∃ x y z : Int, -1 ≤ x ∧ x ≤ (u : Int) - 1 ∧ (r : Int) ≤ y ∧
    y ≤ (r : Int) + v ∧ d = y - x + z * (m : Int)

theorem alternative {u v m r : Nat} {d : Int}
    (w : InWindows u v m r d) :
    (r : Int) - u + 1 ≤ d ∨ d ≤ (r : Int) + v - m + 1 := by
  rcases w with ⟨x, y, z, lo, hi, left, right, eq⟩
  have hm : 0 ≤ (m : Int) := by omega
  by_cases hz : 0 ≤ z
  · have pos := Int.mul_nonneg hz hm
    omega
  · have neg : 0 ≤ -z - 1 := by omega
    have pos := Int.mul_nonneg neg hm
    rw [Int.sub_mul, Int.neg_mul, Int.one_mul] at pos
    omega

theorem lower {a u v m r : Nat} {d : Int} (hu : u ≤ r) (hv : r + v + 2 ≤ m)
    (c : Chain a d) (w : InWindows u v m r d) :
    cost (r - u + 1) (m - 1 - r - v) ≤ 2 * a + 1 := by
  have bound := reach c
  have gap := alternative w
  unfold cost
  omega

/-- Sharpness in the abstract index model, independent of the cycle construction. -/
theorem attainable {u v m r : Nat} (hu : 5 ≤ u) (hr : u ≤ r) (hv : r + v + 2 ≤ m) :
    ∃ (a : Nat) (d : Int), Chain a d ∧ InWindows u v m r d ∧
    cost (r - u + 1) (m - 1 - r - v) = 2 * a + 1 := by
  let p := (r - u + 1 + 2) / 3
  let q := (m - 1 - r - v + 1) / 3
  by_cases hp : p ≤ q
  · refine ⟨p, _, rightmost p, ?_, ?_⟩
    · refine ⟨(r : Int) - 3 * (p : Int), r, 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [Int.zero_mul]) <;> omega
    · unfold cost
      exact congrArg (fun n => 2 * n + 1) (Nat.min_eq_left hp)
  · refine ⟨q, _, leftmost q, ?_, ?_⟩
    · refine ⟨(r : Int) + v - m + 3 * (q : Int) + 1, (r : Int) + v, -1,
          ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [Int.neg_mul, Int.one_mul]) <;> omega
    · have hq : q ≤ p := by omega
      unfold cost
      exact congrArg (fun n => 2 * n + 1) (Nat.min_eq_right hq)

theorem balanced (s : Nat) : cost (3 * s) (3 * s + 1) = 2 * s + 1 := by
  unfold cost
  omega

/-- The components of the auxiliary graph after following omitted edges.
    The indices record the two endpoint counts and the total number of
    steps across the rows. The list remembers the starting positions of
    chains between rows, each oriented from the first row to the second.
    A chain returning to its row, or a cycle, uses a positive even number
    of steps across the rows. -/
inductive Components (u v m r : Nat) : Nat → Nat → Nat → List Int → Prop where
  | empty : Components u v m r 0 0 0 []
  | across {α β t a : Nat} {starts : List Int} {x y z d : Int}
      (old : Components u v m r α β t starts)
      (hx : -1 ≤ x) (hx' : x ≤ (u : Int) - 1)
      (hy : (r : Int) ≤ y) (hy' : y ≤ (r : Int) + v)
      (distinct : x ∉ starts)
      (lifted : d = y - x + z * (m : Int))
      (steps : Chain a d) :
      Components u v m r (α + 1) (β + 1) (t + 2 * a + 1) (x :: starts)
  | first {α β t : Nat} {starts : List Int} (k : Nat)
      (old : Components u v m r α β t starts) :
      Components u v m r (α + 2) β (t + 2 * k + 2) starts
  | second {α β t : Nat} {starts : List Int} (k : Nat)
      (old : Components u v m r α β t starts) :
      Components u v m r α (β + 2) (t + 2 * k + 2) starts
  | loop {α β t : Nat} {starts : List Int} (k : Nat)
      (old : Components u v m r α β t starts) :
      Components u v m r α β (t + 2 * k + 2) starts


theorem direct {u v m r : Nat} {x y z d : Int}
    (hu : u ≤ r) (hv : r + v + 2 ≤ m)
    (hx : -1 ≤ x) (hx' : x ≤ (u : Int) - 1)
    (hy : (r : Int) ≤ y) (hy' : y ≤ (r : Int) + v)
    (lifted : d = y - x + z * (m : Int)) (steps : Chain 0 d) :
    x = -1 ∧ r + v + 2 = m ∧ d = -1 := by
  have bound := reach steps
  have hm : 0 ≤ (m : Int) := by omega
  by_cases hz : 0 ≤ z
  · have pos := Int.mul_nonneg hz hm
    omega
  · have neg : 0 ≤ -z - 1 := by omega
    have pos := Int.mul_nonneg neg hm
    rw [Int.sub_mul, Int.neg_mul, Int.one_mul] at pos
    omega

/-- The two endpoint counts have the parity of the load. At most one
    chain can contribute two ends at the price of a single crossing. -/
theorem count_components {u v m r α β t : Nat} {starts : List Int}
    (hu : u ≤ r) (hv : r + v + 2 ≤ m)
    (G : Components u v m r α β t starts) :
    α % 2 = t % 2 ∧ β % 2 = t % 2 ∧
    α + β ≤ t + (if (-1 : Int) ∈ starts then 1 else 0) ∧
    (α % 2 = 1 → cost (r - u + 1) (m - 1 - r - v) ≤ t) := by
  induction G with
  | empty => simp
  | first k _ ih => omega
  | second k _ ih => omega
  | loop k _ ih => omega
  | @across α β t a starts x y z d _ hx hx' hy hy' distinct lifted steps ih =>
    have w : InWindows u v m r d := ⟨x, y, z, hx, hx', hy, hy', lifted⟩
    have size := lower hu hv steps w
    have bonus :
        α + 1 + (β + 1) ≤ t + 2 * a + 1 +
          (if (-1 : Int) ∈ x :: starts then 1 else 0) := by
      cases a with
      | zero =>
        have e := (direct hu hv hx hx' hy hy' lifted steps).1
        subst x
        simp only [if_neg distinct] at ih
        rw [if_pos (List.mem_cons_self ..)]
        omega
      | succ k =>
        have cap : (if (-1 : Int) ∈ starts then 1 else 0 : Nat) ≤ 1 := by
          split <;> omega
        omega
    exact ⟨by omega, by omega, bonus, by omega⟩

theorem block {u v m r α β t : Nat} {starts : List Int}
    (hu : u ≤ r) (hv : r + v + 2 ≤ m)
    (pa : 0 < α) (pb : 0 < β)
    (G : Components u v m r α β t starts) :
    (α % 2 = 1 → cost (r - u + 1) (m - 1 - r - v) ≤ t) ∧
    (α % 2 = 0 → 4 ≤ t) := by
  obtain ⟨p, q, n, l⟩ := count_components hu hv G
  have cap : (if (-1 : Int) ∈ starts then 1 else 0 : Nat) ≤ 1 := by
    split <;> omega
  exact ⟨l, by omega⟩

/-- One balanced block of an arm, with positive exterior loads.
    Its component record specifies the left and right counts and the
    total number of crossings between rows. -/
structure Arm (s : Nat) where
  α : Nat
  β : Nat
  t : Nat
  starts : List Int
  left : 0 < α
  right : 0 < β
  chains : Components 5 5 (6 * s + 11) (3 * s + 4) α β t starts

theorem arm_load {s : Nat} (hs : 2 ≤ s) (A : Arm s) :
    (A.α % 2 = 1 → 2 * s + 1 ≤ A.t) ∧ (A.α % 2 = 0 → 4 ≤ A.t) := by
  have b := block (by omega) (by omega) A.left A.right A.chains
  rw [show 3 * s + 4 - 5 + 1 = 3 * s by omega,
      show 6 * s + 11 - 1 - (3 * s + 4) - 5 = 3 * s + 1 by omega, balanced] at b
  exact b

/-- Consequence for six interfaces after the two odd arms and the
    even arm have been identified from the positions of the path ends. -/
theorem six {s : Nat} (hs : 2 ≤ s) (A B C : Arm s)
    (ha : A.α % 2 = 1) (hb : B.α % 2 = 1) (hc : C.α % 2 = 0) :
    2 * s + 1 ≤ max A.t (max B.t C.t) ∧
    8 * s + 12 ≤ 2 * A.t + 2 * B.t + 2 * C.t := by
  have p := (arm_load hs A).1 ha
  have q := (arm_load hs B).1 hb
  have r := (arm_load hs C).2 hc
  omega

#print axioms arm_load
#print axioms direct
#print axioms count_components
#print axioms block
#print axioms six
#print axioms reach
#print axioms alternative
#print axioms lower
#print axioms attainable
#print axioms balanced

end BentLayers
