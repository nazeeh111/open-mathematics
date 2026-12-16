import Prophet58.MomentTest
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A semantics for the signed integer calculation. Both variables
are shared across every operation in the expression. -/
namespace Prophet58.Moment.Jet
noncomputable section

structure Square where
  x : ℝ
  y : ℝ
  left : |x| ≤ 1
  right : |y| ≤ 1

def line (p : Square) (a : Jet) : ℝ := (a.c:ℝ)+a.x*p.x+a.y*p.y
def Fits (p : Square) (a : Jet) (v : ℝ) := |(S:ℝ)*v - line p a| ≤ a.error

theorem Spos : 0 < S := by decide
theorem realS : (0:ℝ) < S := Int.cast_pos.mpr Spos

theorem quotient (n d : ℤ) (hd : 0 < d) :
    ((n/d:ℤ):ℝ)*d ≤ n ∧ (n:ℝ) ≤ (((n/d:ℤ):ℝ)+1)*d := by
  have a := Int.emod_add_ediv n d
  have lo := Int.emod_nonneg n hd.ne'
  have hi := Int.emod_lt_of_pos n hd
  have x : (n/d)*d ≤ n := by rw [mul_comm];omega
  have y : n ≤ (n/d+1)*d := by rw [add_mul,one_mul,mul_comm];omega
  exact ⟨by exact_mod_cast x,by exact_mod_cast y⟩

theorem round (n : ℤ) :
    |(n:ℝ)-((n/S:ℤ):ℝ)*S| ≤ S := by
  have t := quotient n S Spos
  exact abs_le.mpr ⟨by linarith only [t.1,realS],by linarith only [t.2]⟩

theorem amp_cast (n : ℤ) : (amp n:ℝ) = |(n:ℝ)| := by
  simp [amp]

theorem spread (a : Jet) (p : Square) :
    |line p a - a.c| ≤ (amp a.x:ℝ)+amp a.y := by
  rw [line,show (a.c:ℝ)+a.x*p.x+a.y*p.y-a.c = a.x*p.x+a.y*p.y by ring,
    amp_cast,amp_cast]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) p.left
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) p.right

theorem exact_center (p : Square) (c : ℤ) : Fits p (flat c) (c/(S:ℝ)) := by
  have s := realS
  unfold Fits line flat
  simp only [Int.cast_zero,zero_mul,add_zero]
  rw [show (S:ℝ)*(c/(S:ℝ))=c by field_simp,sub_self,abs_zero]

theorem base (p : Square) (n : ℕ) : Fits p (whole n) n := by
  simp [Fits,line,whole,flat,mul_comm]

theorem constant (p : Square) (n j : ℕ) (hj : 0 < j) :
    Fits p (coeff n j) (n/(j:ℝ)) := by
  have h := quotient ((n:ℤ)*S) j (by exact_mod_cast hj)
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr hj
  simp only [Fits,line,coeff,Int.cast_zero,Int.cast_one,zero_mul,add_zero]
  rw [abs_le]
  push_cast at h
  constructor
  · rw [le_sub_iff_add_le,← mul_div_assoc,le_div_iff₀ hp]
    linarith only [h.1,hp]
  · rw [sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [h.2]

variable {p : Square} {a b : Jet} {x y : ℝ}

theorem Fits.dev (h : Fits p a x) :
    |(S:ℝ)*x-a.c| ≤ a.width := by
  have u := (abs_add_le _ _).trans (add_le_add (spread a p) h)
  rw [show line p a-a.c+((S:ℝ)*x-line p a) = S*x-a.c by ring] at u
  simpa only [width,Int.cast_add] using u

theorem Fits.absolute (h : Fits p a x) : |(S:ℝ)*x| ≤ a.size := by
  rw [size,Int.cast_add,amp_cast]
  have u := (abs_add_le _ _).trans (add_le_add (le_refl |(a.c:ℝ)|) h.dev)
  rw [show (a.c:ℝ)+(S*x-a.c) = S*x by ring] at u
  exact u

theorem Fits.lb (h : Fits p a x) : (a.lower:ℝ) ≤ (S:ℝ)*x := by
  rw [lower,Int.cast_sub]
  linarith only [(abs_le.mp h.dev).1]

theorem Fits.positive (h : Fits p a x) (u : a.passes = true) : 0 < x := by
  have g : 0 < a.lower := of_decide_eq_true u
  exact pos_of_mul_pos_right ((Int.cast_pos.mpr g).trans_le h.lb) realS.le

theorem Fits.add (f : Fits p a x) (g : Fits p b y) : Fits p (a+b) (x+y) := by
  change Fits p (Jet.add a b) _
  simp only [Fits,line,Jet.add,Int.cast_add] at f g ⊢
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add f g))
  congr 1
  ring

theorem Fits.sub (f : Fits p a x) (g : Fits p b y) : Fits p (a-b) (x-y) := by
  change Fits p (Jet.sub a b) _
  simp only [Fits,line,Jet.sub,Int.cast_sub,Int.cast_add] at f g ⊢
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add f g))
  congr 1
  ring

def offset (a b : Jet) := amp a.c*b.error + amp b.c*a.error + a.width*b.width

def raw (p : Square) (a b : Jet) : ℝ :=
  ((a.c*b.c:ℤ):ℝ)+((a.x*b.c+a.c*b.x:ℤ):ℝ)*p.x+
    ((a.y*b.c+a.c*b.y:ℤ):ℝ)*p.y

theorem Fits.raw_mul (f : Fits p a x) (g : Fits p b y) :
    |(S:ℝ)*((S:ℝ)*(x*y))-raw p a b| ≤ offset a b := by
  have w := mul_le_mul f.dev g.dev (abs_nonneg _) ((abs_nonneg _).trans f.dev)
  have u := mul_le_mul_of_nonneg_left f (abs_nonneg (b.c:ℝ))
  have v := mul_le_mul_of_nonneg_left g (abs_nonneg (a.c:ℝ))
  rw [← abs_mul] at w u v
  simp only [offset,Int.cast_add,Int.cast_mul,amp_cast]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add v u)) w))
  congr 1
  unfold raw line
  push_cast
  ring

theorem raw_error (p : Square) (a b : Jet) :
    |raw p a b - (S:ℝ)*line p (a*b)| ≤ S+S+(S:ℝ) := by
  have f (n : ℤ) {v : ℝ} (hv : |v| ≤ 1) :
      |((n:ℝ)-((n/S:ℤ):ℝ)*S)*v| ≤ S := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (round n)
  have r := f (a.x*b.c+a.c*b.x) p.left
  have s := f (a.y*b.c+a.c*b.y) p.right
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (round (a.c*b.c)) r)) s))
  congr 1
  change raw p a b - (S:ℝ)*line p (Jet.mul a b) = _
  unfold raw line Jet.mul
  ring

theorem Fits.mul (f : Fits p a x) (g : Fits p b y) : Fits p (a*b) (x*y) := by
  unfold Fits
  apply le_of_mul_le_mul_left _ realS
  rw [← abs_of_pos realS,← abs_mul]
  simp only [abs_of_pos realS,mul_sub]
  have v := (abs_add_le _ _).trans (add_le_add (f.raw_mul g) (raw_error p a b))
  rw [sub_add_sub_cancel] at v
  refine v.trans ?_
  change (offset a b:ℝ)+_ ≤ (S:ℝ)*(((offset a b / S + 4:ℤ):ℝ))
  rw [Int.cast_add,Int.cast_ofNat]
  linarith only [(quotient (offset a b) S Spos).2]

end
end Prophet58.Moment.Jet
