import PCTable
import PCWeight

/-!
Direct operations on the bit masks of ordered words. A weight-six
suffix is elementary abelian even when the correction words are only
valid up to central errors of weight at most eleven.
-/

namespace UniversalInvolutionGroup.PC

abbrev Ix := Fin 268

/-- All bits below s vanish. No assumption about bits beyond the
presentation is necessary. -/
def Above (s x : Nat) := ∀ k : Nat, x.testBit k = true → s ≤ k

def low (s x : Nat) := x % 2^s

def high (s x : Nat) := x ^^^ low s x

theorem Above.zero (s : Nat) : Above s 0 := by
  intro k h
  simp at h

theorem Above.start (x : Nat) : Above 0 x := fun _ _ => Nat.zero_le _

theorem Above.of_le {s t x : Nat} (h : Above s x) (l : t ≤ s) : Above t x :=
  fun k hk => Nat.le_trans l (h k hk)

theorem Above.xor {s x y : Nat} (a : Above s x) (b : Above s y) :
    Above s (x ^^^ y) := by
  intro k hk
  rw [Nat.testBit_xor] at hk
  cases hx : x.testBit k
  · rw [hx,Bool.false_xor] at hk
    exact b _ hk
  · exact a _ hx

theorem Above.unit {s k : Nat} (l : s ≤ k) : Above s (2^k) := by
  intro j h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h ▸ l

theorem Above.low_part {s x : Nat} (a : Above s x) (k : Nat) : Above s (low k x) := by
  intro j hj
  rw [low,Nat.testBit_mod_two_pow,Bool.and_eq_true] at hj
  exact a _ hj.2

theorem Above.high_part {s x : Nat} (a : Above s x) (k : Nat) : Above s (high k x) :=
  a.xor (a.low_part _)

theorem Above.of_low_zero {s x : Nat} (e : low s x = 0) : Above s x :=
  fun _ hb => bit_above e hb

theorem high_above (s x : Nat) : Above s (high s x) := by
  intro j hj
  by_cases q : j < s
  · simp [high,low,Nat.testBit_xor,Nat.testBit_mod_two_pow,q] at hj
  · omega

theorem join_parts (s x : Nat) : low s x ^^^ high s x = x := by
  rw [high, Nat.xor_comm x, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem low_bound (s x : Nat) : low s x < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem above_corr {j i : Ix} (lt : i < j) :
    Above (j.val+1) (correction j.val i.val) := by
  intro k hk
  by_cases h : k < 268
  · let u : Ix := ⟨k,h⟩
    exact table_strict j i lt u (List.mem_filter.mpr ⟨all_indices _,hk⟩)
  · omega

variable {n : Nat} {A : Type} (G : GroupLaws A) (g : Fin n → A)
local infixr:70 " * " => G.mul

theorem eval_append (a b : List (Fin n)) :
    eval G g (a ++ b) = eval G g a * eval G g b := by
  induction a with
  | nil => exact (G.oneMul _).symm
  | cons i a ih =>
    change g i * eval G g (a ++ b) = (g i * eval G g a) * eval G g b
    rw [ih, G.assoc]

theorem repr_zero : repr G g 0 = G.one := by rw [repr,word_zero]; rfl

theorem repr_single (i : Fin n) : repr G g (2^i.val) = g i := by
  rw [repr,word_single]
  exact G.mulOne _

theorem word_split (n : Nat) {s x y : Nat} (hx : x < 2^s) (hy : Above s y) :
    word n (x ^^^ y) = word n x ++ word n y := by
  let b := fun z : Nat => fun i : Fin n => z.testBit i.val
  let a := (List.finRange n).take s
  let d := (List.finRange n).drop s
  have lt (i : Fin n) (h : i ∈ a) : i.val < s := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
    unfold a at *
    rw [List.getElem_take, List.getElem_finRange] at eq
    rw [List.length_take] at hj
    have he : j = i.val := congrArg Fin.val eq
    omega
  have low0 (i) (h : i ∈ a) : b y i = false :=
    Bool.eq_false_iff.mpr (fun he => Nat.not_le_of_lt (lt i h) (hy _ he))
  have high0 (i) (h : i ∈ d) : b x i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (in_suffix.mp h)))
  have nil₁ : a.filter (b y) = [] := List.filter_eq_nil_iff.mpr
    (fun i h => Bool.eq_false_iff.mp (low0 i h))
  have nil₂ : d.filter (b x) = [] := List.filter_eq_nil_iff.mpr
    (fun i h => Bool.eq_false_iff.mp (high0 i h))
  have left : a.filter (b (x ^^^ y)) = a.filter (b x) :=
    List.filter_congr (fun i h => by
      change (x ^^^ y).testBit i.val = _
      rw [Nat.testBit_xor, show y.testBit i.val = false from low0 i h, Bool.xor_false])
  have right : d.filter (b (x ^^^ y)) = d.filter (b y) :=
    List.filter_congr (fun i h => by
      change (x ^^^ y).testBit i.val = _
      rw [Nat.testBit_xor, show x.testBit i.val = false from high0 i h, Bool.false_xor])
  have split (z) : word n z = a.filter (b z) ++ d.filter (b z) := by
    unfold word a d
    rw [← List.filter_append, List.take_append_drop]
  rw [split,split x,split y,left,right,nil₁,nil₂,List.append_nil,List.nil_append]

theorem repr_split {s x y : Nat} (hx : x < 2^s) (hy : Above s y) :
    repr G g (x ^^^ y) = repr G g x * repr G g y := by
  rw [repr,word_split n hx hy,eval_append]; rfl

theorem repr_parts (s x : Nat) :
    repr G g x = repr G g (low s x) * repr G g (high s x) := by
  rw [← repr_split G g (low_bound s x) (high_above s x),join_parts]

theorem repr_push (i : Fin n) {x : Nat} (above : Above (i.val+1) x) :
    repr G g (2^i.val ^^^ x) = g i * repr G g x := by
  have lt : 2^i.val < 2^(i.val+1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos i.val; omega
  rw [repr_split G g lt above,repr_single]

theorem repr_unpack (i : Fin n) {x : Nat} (h : low (i.val+1) x = 2^i.val) :
    repr G g x = g i * repr G g (x ^^^ 2^i.val) := by
  rw [repr_parts G g (i.val+1) x, high, h, repr_single]

theorem repr_flip (i : Fin n) {x : Nat} (bound : x < 2^(i.val+1))
    (sq : square G.mul (g i) = G.one) :
    repr G g (x ^^^ 2^i.val) = repr G g x * g i := by
  have aux (y : Nat) (h : y < 2^i.val) :
      repr G g (y ^^^ 2^i.val) = repr G g y * g i := by
    rw [repr_split G g h (Above.unit (Nat.le_refl _)), repr_single]
  by_cases q : x < 2^i.val
  · exact aux _ q
  have s : x ^^^ 2^i.val < 2^i.val := by
    have b : x.testBit i.val = true := by
      have one : x / 2^i.val = 1 := by
        have up : x / 2^i.val < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i.val)).mpr
            (by rw [Nat.pow_succ,Nat.mul_comm] at bound; exact bound)
        have dn : 1 ≤ x / 2^i.val :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos i.val)).mpr (by rw [Nat.one_mul]; omega)
        omega
      rw [Nat.testBit_to_div_mod,one]
      decide
    have eq : x ^^^ 2^i.val = low i.val x := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor,Nat.testBit_two_pow,low,Nat.testBit_mod_two_pow]
      rcases Nat.lt_trichotomy j i.val with hl|he|hg
      · simp [hl, Nat.ne_of_gt hl]
      · simp [he,b]
      · have z := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) hg))
        simp [z,Nat.ne_of_lt hg]
    rw [eq]; exact low_bound _ _
  have h := aux _ s
  rw [Nat.xor_assoc, Nat.xor_self,Nat.xor_zero] at h
  rw [h,G.assoc,show g i * g i = G.one from sq,G.mulOne]

end UniversalInvolutionGroup.PC
