import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Shorten a gap between two groups of mixed-radix digits in a product
of normalized rotations. Exponents are indexed by integers, with
the two pieces of an exponent at place value B stored in Place.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GolayDescent

structure Place where
  lo : ℤ
  hi : ℤ

def atPlace (B : ℤ) (x : Place) := x.lo + B * x.hi

def zero : Place := ⟨0, 0⟩
def add (x y : Place) : Place := ⟨x.lo + y.lo, x.hi + y.hi⟩
def sub (x y : Place) : Place := ⟨x.lo - y.lo, x.hi - y.hi⟩

theorem at_add (B : ℤ) (x y : Place) :
    atPlace B (add x y) = atPlace B x + atPlace B y := by
  simp only [atPlace, add]
  ring

theorem at_sub (B : ℤ) (x y : Place) :
    atPlace B (sub x y) = atPlace B x - atPlace B y := by
  simp only [atPlace, sub]
  ring

theorem place_compare {B : ℤ} {x y : Place} (h : |x.lo - y.lo| < B) :
    atPlace B x < atPlace B y ↔ x.hi < y.hi ∨ x.hi = y.hi ∧ x.lo < y.lo := by
  have b : 0 < B := (abs_nonneg _).trans_lt h
  have ab := abs_lt.mp h
  unfold atPlace
  rcases lt_trichotomy x.hi y.hi with l | e | r
  · have m := mul_le_mul_of_nonneg_left (show x.hi + 1 ≤ y.hi by omega) b.le
    rw [mul_add, mul_one] at m
    exact iff_of_true (by omega) (Or.inl l)
  · rw [e]
    simp
  · have m := mul_le_mul_of_nonneg_left (show y.hi + 1 ≤ x.hi by omega) b.le
    rw [mul_add, mul_one] at m
    exact iff_of_false (by omega) (by omega)

theorem place_eq {B B' : ℤ} {x y : Place}
    (h : |x.lo - y.lo| < B) (h' : |x.lo - y.lo| < B') :
    atPlace B x = atPlace B y ↔ atPlace B' x = atPlace B' y := by
  have h₁ := (place_compare h).trans (place_compare h').symm
  have k : |y.lo - x.lo| < B := (abs_sub_comm _ _).trans_lt h
  have k' : |y.lo - x.lo| < B' := (abs_sub_comm _ _).trans_lt h'
  have h₂ := (place_compare k).trans (place_compare k').symm
  omega

variable {K : Type*} [Field K]

/-- The coefficient at i after applying the listed D^d R(t)
stages to the column (1,0). -/
def word : List (ℤ × K) → ℤ → K × K
  | [], i => if i = 0 then (1,0) else (0,0)
  | (d,t) :: w, i =>
      ((word w i).1 - t * (word w i).2, t * (word w (i-d)).1 + (word w (i-d)).2)

def Proper (w : List (ℤ × K)) := ∀ q ∈ w, 0 < q.1 ∧ q.2 ≠ 0

theorem word_neg {w : List (ℤ × K)} (hp : Proper w) {i : ℤ} (hi : i < 0) :
    word w i = (0,0) := by
  induction w generalizing i with
  | nil => simp [word, hi.ne]
  | cons q w ih =>
    rcases q with ⟨d,t⟩
    have h : 0 < d := (hp (d,t) (by simp)).1
    have tl : Proper w := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [word, ih tl hi, ih tl (show i - d < 0 by omega), mul_zero, sub_zero, add_zero]

theorem word_init {w : List (ℤ × K)} (hp : Proper w) : word w 0 = (1,0) := by
  induction w with
  | nil => simp [word]
  | cons q w ih =>
    rcases q with ⟨d,t⟩
    have h : 0 < d := (hp (d,t) (by simp)).1
    have tl : Proper w := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [word, ih tl, word_neg tl (show 0 - d < 0 by omega), mul_zero, sub_zero, add_zero]

theorem peel_support {i d : ℤ} {t : K} {w : List (ℤ × K)}
    (unit : 1 + t^2 ≠ 0) (h : word w i ≠ (0,0)) :
    word ((d,t)::w) i ≠ (0,0) ∨ word ((d,t)::w) (i+d) ≠ (0,0) := by
  by_contra! nh
  have f := congrArg Prod.fst nh.1
  have g := congrArg Prod.snd nh.2
  simp only [word, add_sub_cancel_right] at f g
  have z : (word w i).2 = 0 := by
    apply (mul_eq_zero.mp (show (1 + t^2) * (word w i).2 = 0 from ?_)).resolve_left unit
    calc
      _ = (t * (word w i).1 + (word w i).2) - t * ((word w i).1 - t * (word w i).2) := by ring
      _ = 0 := by rw [g, f, mul_zero, sub_zero]
  rw [z, mul_zero, sub_zero] at f
  exact h (Prod.ext f z)

/-- Each high/low pair carries its original rotation. -/
def evalWord (B : ℤ) (w : List (Place × K)) : List (ℤ × K) :=
  w.map (fun u => (atPlace B u.1,u.2))

def cost : List (Place × K) → ℤ
  | [] => 0
  | (x,_)::w => |x.lo| + cost w

omit [Field K] in
theorem cost_nonneg (w : List (Place × K)) : 0 ≤ cost w := by
  induction w with
  | nil => exact le_rfl
  | cons q w ih =>
    rcases q with ⟨x,t⟩
    exact add_nonneg (abs_nonneg _) ih

/-- Recover places for all delays from places at occupied sites only. -/
theorem lift_delays (B : ℤ) (w : List (ℤ × K)) (hp : Proper w)
    (hn : ∀ q ∈ w, 1 + q.2^2 ≠ 0) (L : ℤ) (hl : 0 ≤ L)
    (h : ∀ i, word w i ≠ (0,0) → ∃ x, atPlace B x = i ∧ |x.lo| ≤ L) :
    ∃ v : List (Place × K), evalWord B v = w ∧
      cost v ≤ (2^w.length - 1) * L := by
  induction w generalizing L with
  | nil => exact ⟨[], rfl, by simp [cost]⟩
  | cons q w ih =>
    rcases q with ⟨d,t⟩
    have nt : t ≠ 0 := (hp (d,t) (by simp)).2
    have n : 1 + t^2 ≠ 0 := hn (d,t) (by simp)
    have tl : Proper w := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hx : word ((d,t)::w) d ≠ (0,0) := by
      intro bad
      have s := congrArg Prod.snd bad
      simp only [word, sub_self, word_init tl, mul_one, add_zero] at s
      exact nt s
    obtain ⟨x, dx, cx⟩ := h d hx
    have lifted : ∀ i, word w i ≠ (0,0) →
        ∃ y, atPlace B y = i ∧ |y.lo| ≤ 2*L := by
      intro i hi
      rcases peel_support (d := d) n hi with a | b
      · obtain ⟨y, dy, cy⟩ := h i a
        exact ⟨y, dy, by omega⟩
      · obtain ⟨y, dy, cy⟩ := h (i+d) b
        exact ⟨sub y x, by rw [at_sub, dy, dx, add_sub_cancel_right], by
          have zz := abs_sub (y.lo) (x.lo)
          change |y.lo - x.lo| ≤ 2 * L
          omega⟩
    obtain ⟨v, dv, cv⟩ := ih tl (fun u hu => hn u (List.mem_cons_of_mem _ hu))
      (2*L) (by omega) lifted
    refine ⟨(x,t)::v, ?_, ?_⟩
    · change (atPlace B x, t) :: evalWord B v = _
      rw [dx, dv]
    · rw [cost, List.length_cons, pow_succ]
      calc
        _ ≤ L + (2^w.length - 1) * (2*L) := add_le_add cx cv
        _ = _ := by ring

/-- A choice of a subset of the delays. Distinct paths may coincide. -/
def Choice : List (Place × K) → Place → Prop
  | [], y => y = zero
  | (x,_)::v, y => ∃ u, Choice v u ∧ (y = u ∨ y = add x u)

omit [Field K] in
theorem choice_zero (v : List (Place × K)) : Choice v zero := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    rcases q with ⟨x,t⟩
    exact ⟨zero,ih,Or.inl rfl⟩

omit [Field K] in
theorem choice_diff {v : List (Place × K)} {x y : Place}
    (hx : Choice v x) (hy : Choice v y) :
    |x.lo - y.lo| ≤ cost v := by
  induction v generalizing x y with
  | nil =>
    change x = zero at hx
    change y = zero at hy
    simp [hx,hy,cost]
  | cons q v ih =>
    rcases q with ⟨z,t⟩
    rw [Choice] at hx hy
    obtain ⟨u,hu,eu⟩ := hx
    obtain ⟨w,hw,ew⟩ := hy
    have ab := abs_le.mp (ih hu hw)
    have al := abs_le.mp (le_refl |z.lo|)
    rw [cost]
    apply abs_le.mpr
    rcases eu with rfl | rfl <;> rcases ew with rfl | rfl <;>
      (try simp only [add]) <;> omega

theorem coefficient_congr {B B' : ℤ} {v : List (Place × K)} {i j : ℤ}
    (h : ∀ x, Choice v x → (atPlace B x = i ↔ atPlace B' x = j)) :
    word (evalWord B v) i = word (evalWord B' v) j := by
  induction v generalizing i j with
  | nil =>
    have u := h zero (choice_zero _)
    simp only [atPlace, zero, mul_zero, add_zero] at u
    simp only [evalWord, List.map_nil, word, eq_comm (a := i), eq_comm (a := j), u]
  | cons q v ih =>
    rcases q with ⟨z,t⟩
    have g : word (evalWord B v) i = word (evalWord B' v) j :=
      ih (fun x hx => h x ⟨x,hx,Or.inl rfl⟩)
    have g' : word (evalWord B v) (i - atPlace B z) =
        word (evalWord B' v) (j - atPlace B' z) := by
      apply ih
      intro x hx
      have l := h (add z x) ⟨x,hx,Or.inr rfl⟩
      rw [at_add, at_add] at l
      omega
    change word ((atPlace B z,t)::evalWord B v) i =
      word ((atPlace B' z,t)::evalWord B' v) j
    simp only [word, g, g']

theorem nonzero_choice {B : ℤ} {v : List (Place × K)} {i : ℤ}
    (h : word (evalWord B v) i ≠ (0,0)) :
    ∃ x, Choice v x ∧ atPlace B x = i := by
  induction v generalizing i with
  | nil =>
    by_cases z : i = 0
    · exact ⟨zero,choice_zero _,by simp [atPlace,zero,z]⟩
    · exact absurd (by simp [evalWord,word,z]) h
  | cons q v ih =>
    rcases q with ⟨x,t⟩
    by_cases g : word (evalWord B v) i = (0,0)
    · have g' : word (evalWord B v) (i - atPlace B x) ≠ (0,0) := by
        intro bad
        apply h
        change word ((atPlace B x,t)::evalWord B v) i = _
        simp [word,g,bad]
      obtain ⟨y,c,e⟩ := ih g'
      exact ⟨add x y,⟨y,c,Or.inr rfl⟩,by rw [at_add, e]; omega⟩
    · obtain ⟨y,c,e⟩ := ih g
      exact ⟨y,⟨y,c,Or.inl rfl⟩,e⟩

theorem proper_relocate {v : List (Place × K)} {B B' : ℤ} (hp : Proper (evalWord B v))
    (c : cost v < B) (c' : cost v < B') : Proper (evalWord B' v) := by
  induction v with
  | nil =>
    intro q h
    simp [evalWord] at h
  | cons q v ih =>
    rcases q with ⟨x,t⟩
    change Proper ((atPlace B x,t)::evalWord B v) at hp
    have hd : 0 < atPlace B x ∧ t ≠ 0 := hp _ (List.mem_cons_self ..)
    have cv := cost_nonneg v
    have a := abs_nonneg x.lo
    rw [cost] at c c'
    have z : |zero.lo - x.lo| = |x.lo| := by simp [zero]
    have comp := (place_compare (x := zero) (y := x) (B := B) (by omega)).trans
      (place_compare (B := B') (by omega)).symm
    simp only [atPlace, zero, mul_zero, add_zero] at comp
    change Proper ((atPlace B' x,t)::evalWord B' v)
    intro u hu
    rcases List.mem_cons.mp hu with eq | mem
    · subst u
      exact ⟨comp.mp hd.1,hd.2⟩
    · exact ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (by omega) (by omega) u mem

/-- Lowering (or raising) a place value preserves the coefficients at all
prescribed places and cannot create new occupied sites. The original
rotation parameters, in order, occur in both evaluations of v. Only the
old word is assumed to have support at the prescribed places. -/
theorem shorten (w : List (ℤ × K)) (hp : Proper w)
    (hn : ∀ q ∈ w, 1 + q.2^2 ≠ 0) (L B B' : ℤ) (hl : 0 ≤ L)
    (h : ∀ i, word w i ≠ (0,0) → ∃ x, atPlace B x = i ∧ |x.lo| ≤ L)
    (b : 2^w.length * L < B) (b' : 2^w.length * L < B') :
    ∃ v : List (Place × K), evalWord B v = w ∧ Proper (evalWord B' v) ∧
      (evalWord B' v).map Prod.snd = w.map Prod.snd ∧
      (∀ x, |x.lo| ≤ L → word (evalWord B' v) (atPlace B' x) = word w (atPlace B x)) ∧
      (∀ i, word (evalWord B' v) i ≠ (0,0) →
        ∃ x, |x.lo| ≤ L ∧ atPlace B' x = i ∧ word (evalWord B' v) i = word w (atPlace B x)) := by
  obtain ⟨v,ev,c⟩ := lift_delays B w hp hn L hl h
  rw [sub_mul, one_mul] at c
  have cv : cost v < B := by omega
  have cv' : cost v < B' := by omega
  have coeff : ∀ x : Place, |x.lo| ≤ L →
      word (evalWord B' v) (atPlace B' x) = word w (atPlace B x) := by
    intro x hx
    rw [← ev]
    apply coefficient_congr
    intro y hy
    have yd := choice_diff hy (choice_zero v)
    simp only [zero, sub_zero] at yd
    have bound := abs_sub y.lo x.lo
    exact place_eq (by omega) (by omega)
  refine ⟨v,ev,proper_relocate (ev.symm ▸ hp) cv cv',?_,coeff,?_⟩
  · rw [← ev]
    simp only [evalWord,List.map_map, Function.comp_def]
  · intro i hi
    obtain ⟨x,hx,ex⟩ := nonzero_choice hi
    have transfer : word (evalWord B' v) i = word w (atPlace B x) := by
      rw [← ex, ← ev]
      apply coefficient_congr
      intro y hy
      exact place_eq ((choice_diff hy hx).trans_lt cv') ((choice_diff hy hx).trans_lt cv)
    obtain ⟨y,ey,cy⟩ := h (atPlace B x) (by rw [← transfer]; exact hi)
    have xe := choice_diff hx (choice_zero v)
    simp only [zero, sub_zero] at xe
    have bound := abs_sub y.lo x.lo
    have e' : atPlace B' y = atPlace B' x := (place_eq (B := B) (by omega) (by omega)).mp ey
    exact ⟨y,cy,e'.trans ex,by rw [ey,transfer]⟩

#print axioms shorten
end GolayDescent
