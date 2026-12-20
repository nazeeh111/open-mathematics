import Prophet58.ChannelForm
import Mathlib.Data.Real.Basic

/-! Soundness for each individual position of a packed comparison. -/
namespace Prophet58.Channel.Form
noncomputable section

def Realizes (n : ℕ) (x : Form) (f : ℕ → ℝ) : Prop :=
  x.bound < flag → ∀ i < n, digit x.p i ≤ x.bound ∧
    digit x.q i ≤ x.bound ∧ (digit x.p i : ℝ) - digit x.q i = f i

variable {n i d c : ℕ} {x y : Form} {f g : ℕ → ℝ}

theorem digit_zero (i : ℕ) : digit 0 i = 0 := by simp [digit,atPos]

theorem row_ok (n z d : ℕ) :
    Realizes n (row n z d) (fun i => (entry z (i+d) : ℝ)) := by
  intro _ i h
  simp only [entry,row,and_digit,digit_shift,copies_digit (show limit < radix by decide) h,
    digit_zero,Nat.cast_zero,sub_zero]
  exact ⟨Nat.and_le_right, Nat.zero_le _, trivial⟩

theorem lit_ok (n c : ℕ) :
    Realizes n (lit n c) (fun _ => (c:ℝ)) := by
  intro h i hi
  have e : c < radix := lt_trans h (show flag < radix by decide)
  simp only [lit,copies_digit e hi,digit_zero,Nat.cast_zero,sub_zero]
  exact ⟨le_rfl,Nat.zero_le _,trivial⟩

theorem Realizes.add (u : Realizes n x f) (v : Realizes n y g) :
    Realizes n (x+y) (fun i => f i + g i) := by
  intro h i hi
  change x.bound+y.bound < flag at h
  have a := u (by omega : x.bound < flag)
  have b := v (by omega : y.bound < flag)
  have m : x.bound + y.bound < radix := lt_trans h (show flag < radix by decide)
  have p (j : ℕ) (hj : j < n) : digit x.p j + digit y.p j ≤ x.bound+y.bound :=
    Nat.add_le_add (a j hj).1 (b j hj).1
  have q (j : ℕ) (hj : j < n) : digit x.q j + digit y.q j ≤ x.bound+y.bound :=
    Nat.add_le_add (a j hj).2.1 (b j hj).2.1
  change digit (x.p+y.p) i ≤ x.bound+y.bound ∧ digit (x.q+y.q) i ≤ x.bound+y.bound ∧
    ((digit (x.p+y.p) i:ℝ)-digit (x.q+y.q) i = _)
  rw [add_digit (fun j hj => lt_of_le_of_lt (p j hj) m) hi,
    add_digit (fun j hj => lt_of_le_of_lt (q j hj) m) hi,Nat.cast_add,Nat.cast_add]
  refine ⟨p i hi,q i hi,?_⟩
  dsimp only
  rw [← (a i hi).2.2,← (b i hi).2.2]
  ring

theorem Realizes.neg (u : Realizes n x f) :
    Realizes n (-x) (fun i => -f i) := by
  intro h i hi
  obtain ⟨a,b,v⟩ := u h i hi
  exact ⟨b,a,(neg_sub _ _).symm.trans (congrArg Neg.neg v)⟩

theorem Realizes.sub (u : Realizes n x f) (v : Realizes n y g) :
    Realizes n (x-y) (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem Realizes.scale (u : Realizes n x f) (c : ℕ) :
    Realizes n (times c x) (fun i => (c:ℝ)*f i) := by
  intro h i hi
  change c*x.bound < flag at h
  rcases Nat.eq_zero_or_pos c with e|hp
  · simp [e,times,digit_zero]
  have h0 := u (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp) h)
  have m := lt_trans h (show flag < radix by decide)
  have p (j : ℕ) (hj : j < n) : c*digit x.p j ≤ c*x.bound :=
    Nat.mul_le_mul_left _ (h0 j hj).1
  have q (j : ℕ) (hj : j < n) : c*digit x.q j ≤ c*x.bound :=
    Nat.mul_le_mul_left _ (h0 j hj).2.1
  simp only [times,scale_digit (fun j hj => lt_of_le_of_lt (p j hj) m) hi,
    scale_digit (fun j hj => lt_of_le_of_lt (q j hj) m) hi,Nat.cast_mul,← mul_sub,
    (h0 i hi).2.2]
  exact ⟨p i hi,q i hi,trivial⟩

theorem Realizes.transform (u : Realizes n x f) (v : ∀ i < n, f i = g i) :
    Realizes n x g := by
  intro h i hi
  rw [← v i hi]
  exact u h i hi

theorem Realizes.check (u : Realizes n x f) (h : nonneg n x = true) (hi : i < n) :
    0 ≤ f i := by
  simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
  have j := u h.1
  have t := test_sound h.2 (fun k hk => lt_of_le_of_lt (j k hk).2.1 h.1)
    (fun k hk => lt_of_le_of_lt (j k hk).1 h.1) hi
  rw [← (j i hi).2.2]
  exact sub_nonneg.mpr (by exact_mod_cast t)

theorem Realizes.compare (u : Realizes n x f) (v : Realizes n y g)
    (h : le n x y = true) (hi : i < n) : f i ≤ g i :=
  sub_nonneg.mp ((v.sub u).check h hi)

end
end Prophet58.Channel.Form
