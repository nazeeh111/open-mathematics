import Comparison.Choice
import Comparison.Block

/-! A vector of certified quadratic upper bounds on consecutive cells.
The same two packed vectors may pay for an entire price polygon. -/
namespace Prophet58.Support
open Set Channel Channel.Form

structure Ordinates where
  left : Form
  mid : Form
  ok : Bool

namespace Ordinates
def add (x y : Ordinates) : Ordinates :=
  ⟨x.left+y.left,x.mid+y.mid,x.ok && y.ok⟩
def multiply (k : ℕ) (x : Ordinates) : Ordinates :=
  ⟨times k x.left,times k x.mid,x.ok⟩

def term (n a v c : ℕ) (d : Shift) : Ordinates :=
  let x := packed (n+1) a v c d.l d.r true false
  let y := packed (n+1) a v c d.l d.r true true
  ⟨packed (n+1) a v c d.l d.r false false,Choice.value (n+1) x y,Choice.check (n+1) x y⟩

def check (n D : ℕ) (x y : Ordinates) (w : Tariffs) : Bool :=
  x.ok && y.ok && fits (n+1) D x.left y.left (lines w.rates) &&
    fits (n+1) D x.mid y.mid (lines w.rates)

noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {n i a v c m : ℕ} {t l : ℝ} {w : Tariffs} {d : Shift}
  {b : Band} {x y : Ordinates} {F G : ℕ → ℝ → ℝ}

def Bounds (n : ℕ) (x : Ordinates) (F : ℕ → ℝ → ℝ) : Prop :=
  x.ok = true → ∃ f g : ℕ → ℝ,
    Realizes (n+1) x.left f ∧ Realizes (n+1) x.mid g ∧
    ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1,
      2*(S:ℝ)^2*F i t ≤ quad (f i) (g i) (f (i+1)) t

theorem Bounds.combine (p : Bounds n x F) (q : Bounds n y G) :
    Bounds n (add x y) (fun i t => F i t + G i t) := by
  intro h
  have b := (Bool.and_eq_true _ _).mp h
  obtain ⟨f,g,a₀,a₁,r⟩ := p b.1
  obtain ⟨u,v,b₀,b₁,s⟩ := q b.2
  refine ⟨_,_,a₀.add b₀,a₁.add b₁,fun i hi t ht => ?_⟩
  rw [mul_add]
  exact (add_le_add (r i hi t ht) (s i hi t ht)).trans_eq (by unfold quad; ring)

theorem Bounds.scale (p : Bounds n x F) (k : ℕ) :
    Bounds n (multiply k x) (fun i t => (k:ℝ)*F i t) := by
  intro h
  obtain ⟨f,g,a₀,a₁,r⟩ := p h
  refine ⟨_,_,a₀.scale k,a₁.scale k,fun i hi t ht => ?_⟩
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (r i hi t ht) (Nat.cast_nonneg k)).trans_eq
    (by unfold quad; ring)

def position (b : Band) (c i : ℕ) (t : ℝ) := (((i:ℤ)+c-b.offset:ℤ):ℝ)+t

def above (b : Band) (a v c : ℕ) (d : Shift) (i : ℕ) (t : ℝ) :=
  let q := position b c i t
  heightAt (b.profile a) (q-d.val c) -
    (heightAt (b.profile v) q-d.val c*slopeAt (b.profile v) q)

theorem term_ok (ha : b.shape a = true) (hv : b.shape v = true)
    (hc : 2 ≤ c) (hu : c+(n+1)+1 ≤ b.len+b.offset)
    (hd : d.ok b (n+1) = true) :
    Bounds n (term n a v c d) (above b a v c d) := by
  intro h
  simp only [term] at h
  have dd := Shift.frac hd c
  simp only [Shift.ok,decide_eq_true_eq] at hd
  have base := packed_ok (c:=c) ha hv hc hd.1
    (show max c d.l+(n+1)+1 ≤ b.len+b.offset by omega) hd.2.2
  have left := base false false (fun _ => rfl)
  obtain ⟨g,ok,hi⟩ := Choice.sound (base true false (by simp)) (base true true (by simp)) h
  refine ⟨_,g,left,ok,fun i hv' t ht => ?_⟩
  let k : ℤ := (i:ℤ)+c-b.offset
  let q := position b c i t
  obtain ⟨e,vv⟩ := ex_bound (b.profile a) (b.profile v) k (d.int c) dd ht
    (show q-d.val c=(k:ℝ)+t-d.val c from rfl)
  rw [show q-d.val c-((k:ℝ)+t) = -d.val c by change _ - q = _; ring,
    neg_mul,← sub_eq_add_neg] at vv
  have up : 2*(S:ℝ)^2 * ex (b.profile a) (b.profile v) k (d.int c) (d.val c) true e ≤ g i := by
    have r := hi i (by omega)
    cases e
    · exact r.1
    exact r.2
  refine (mul_le_mul_of_nonneg_left vv (by positivity : 0 ≤ 2*(S:ℝ)^2)).trans ?_
  rw [show ((i+1:ℕ):ℤ)+c-b.offset=k+1 by unfold k; omega]
  have hquad (a b c s : ℝ) :
      s * quad a b c t = quad (s*a) (s*b) (s*c) t := by unfold quad; ring
  rw [hquad]
  exact quad_mono ht le_rfl up le_rfl

end
end Ordinates
end Prophet58.Support

