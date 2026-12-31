import Comparison.Packed
import Comparison.Pricing
import Comparison.Interpolation
import Prophet58.ChannelPrices

/-! A common tangent on a whole block of spline cells. The same block
can be checked twice with different selection budgets. Only the offset
of the selection child has to change. -/
namespace Prophet58.Support
open Channel Channel.Form Set

/-- A displacement is the whole-cell shift c - l and a fraction of
a cell. The origin c is the position of the first tangent point in
the padded row. A negative shift evaluates the profile to the right. -/
structure Shift where
  l : ℕ
  r : ℕ

def Shift.ok (d : Shift) (b : Band) (n : ℕ) : Bool :=
  decide (2 ≤ d.l ∧ d.l+n+1 ≤ b.len+b.offset ∧ d.r ≤ S)

def Shift.int (d : Shift) (c : ℕ) : ℤ := (c:ℤ)-d.l

noncomputable def Shift.val (d : Shift) (c : ℕ) : ℝ := (c:ℝ)-d.l+(d.r:ℝ)/S

theorem Shift.frac {d : Shift} {b : Band} {n : ℕ} (h : d.ok b n = true) (c : ℕ) :
    d.val c - d.int c ∈ Icc (0:ℝ) 1 := by
  unfold Shift.ok at h
  have r : d.r ≤ S := (of_decide_eq_true h).2.2
  have f : d.val c - d.int c = (d.r:ℝ)/S := by
    unfold Shift.val Shift.int
    push_cast
    ring
  rw [f]
  exact ⟨div_nonneg (Nat.cast_nonneg _) S_pos.le,(div_le_one S_pos).mpr (by exact_mod_cast r)⟩

structure Tariffs where
  deg : ℕ
  mu : ℕ
  rates : List (ℕ × ℕ × ℕ)

def Tariffs.valid (w : Tariffs) : Bool := slopeTest w.deg w.mu w.rates
noncomputable def Tariffs.amount (w : Tariffs) (b : Band) : ℝ := b.scaleX * weight w.mu

structure TestBlock where
  c : ℕ
  n : ℕ
  right : Shift
  left : Shift

namespace TestBlock

def den (b : Band) : ℕ := 2*S*S*b.R*U

def side (s : TestBlock) (w : Tariffs) (b : Band) (a v K M : ℕ)
    (mid edge₁ edge₂ : Bool) : Bool :=
  let n := s.n+1
  fits n (den b)
    (times M (packed n a v s.c s.right.l s.right.r mid edge₁))
    (times K (packed n v v s.c s.left.l s.left.r mid edge₂))
    (lines w.rates)

def valid (s : TestBlock) (w : Tariffs) (b : Band) (a v K M : ℕ) : Bool :=
  decide (2 ≤ s.c ∧ s.c+(s.n+1)+1 ≤ b.len+b.offset) &&
  s.right.ok b (s.n+1) && s.left.ok b (s.n+1) &&
  s.side w b a v K M false false false &&
  s.side w b a v K M true false false &&
  s.side w b a v K M true true false &&
  s.side w b a v K M true false true &&
  s.side w b a v K M true true true

noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
variable {s : TestBlock} {b : Band} {w : Tariffs} {a v i K M : ℕ}

def idx (s : TestBlock) (b : Band) (i : ℕ) : ℤ := (i:ℤ)+s.c-b.offset

def amount (a v : ℕ) (s : TestBlock) (b : Band) (d : Shift)
    (mid e : Bool) (i : ℕ) : ℝ :=
  ex (b.profile a) (b.profile v) (s.idx b i) (d.int s.c) (d.val s.c) mid e

theorem scaled {d : Shift} (ha : b.shape a = true) (hv : b.shape v = true)
    (hc : 2 ≤ s.c) (h : s.c+(s.n+1)+1 ≤ b.len+b.offset)
    (hd : d.ok b (s.n+1) = true) (mid e : Bool) (he : mid=false → e=false)
    (N : ℕ) (hr : 1 ≤ b.R) :
    Realizes (s.n+1) (times N (packed (s.n+1) a v s.c d.l d.r mid e))
      (fun i => (den b:ℝ) * (N * amount a v s b d mid e i / b.scaleX)) := by
  unfold Shift.ok at hd
  obtain ⟨hl,ht,hf⟩ := of_decide_eq_true hd
  have c := packed_ok (c:=s.c) ha hv hc hl
    (show max s.c d.l+(s.n+1)+1 ≤ b.len+b.offset by omega) hf mid e he
  have p := Band.scale_pos (b:=b) hr
  have g : (den b:ℝ) = 2*S^2*b.scaleX := by
    simp only [den,Band.scaleX,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine (c.scale N).transform ?_
  intro i _
  rw [g,mul_assoc _ b.scaleX,mul_div_cancel₀ _ p.ne']
  unfold amount idx Shift.int Shift.val
  ring

theorem vertex (ha : b.shape a = true) (hv : b.shape v = true)
    (hr : 1 ≤ b.R) (hw : w.valid = true) (ok : s.valid w b a v K M = true)
    (hi : i ≤ s.n) (mid e f : Bool) (he : mid=false → e=false)
    (hf : mid=false → f=false) {l : ℝ} (hl : 0 ≤ l) :
    M * amount a v s b s.right mid e i +
      l*K * amount v v s b s.left mid f i ≤ w.amount b * l^(w.deg+1) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc,h⟩,r⟩,t⟩,ef⟩,a₁⟩,a₂⟩,a₃⟩,a₄⟩ := ok
  have z : s.side w b a v K M mid e f = true := by
    cases mid
    · rw [he rfl,hf rfl];exact ef
    cases e
    · cases f
      · exact a₁
      · exact a₃
    · cases f
      · exact a₂
      · exact a₄
  have p := Band.scale_pos (b:=b) hr
  have d : 0 < den b := by
    have : 0 < b.R := hr
    unfold den S U
    positivity
  have g := fits_sound (A:=fun i => M * amount a v s b s.right mid e i / b.scaleX)
    (B:=fun i => K * amount v v s b s.left mid f i / b.scaleX)
    (ps:=w.rates) (d:=w.deg) (μ:=w.mu) d (scaled ha hv hc h r mid e he M hr)
    (scaled hv hv hc h t mid f hf K hr) hw z (show i < s.n+1 by omega) hl
  rw [← mul_div_assoc,← add_div,div_le_iff₀ p] at g
  unfold Tariffs.amount
  linarith only [g]

theorem cell (ha : b.shape a = true) (hv : b.shape v = true)
    (hr : 1 ≤ b.R) (hw : w.valid = true) (ok : s.valid w b a v K M = true)
    (hi : i < s.n) {l : ℝ} (hl : 0 ≤ l) :
    CellBound (b.profile a) (b.profile v) (s.idx b i)
      (s.right.int s.c) (s.left.int s.c) (-s.right.val s.c) (s.left.val s.c)
      M (l*K) (w.amount b * l^(w.deg+1)) := by
  have f := vertex ha hv hr hw ok hi.le
  have g := vertex ha hv hr hw ok (show i+1 ≤ s.n by omega)
    false false false (fun _ => rfl) (fun _ => rfl) hl
  have j : s.idx b (i+1) = s.idx b i+1 := by unfold idx;omega
  unfold CellBound
  simp only [neg_neg]
  refine ⟨f false false false (fun _ => rfl) (fun _ => rfl) hl,
    fun e d => f true e d (by simp) (by simp) hl,?_⟩
  unfold amount at g
  rw [j] at g
  exact g

theorem atPoint (ha : b.shape a = true) (hv : b.shape v = true)
    (hr : 1 ≤ b.R) (hw : w.valid = true) (ok : s.valid w b a v K M = true)
    (hi : i < s.n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let q := (s.idx b i:ℝ)+t
    let x := q - s.right.val s.c
    let z := s.left.val s.c - s.right.val s.c
    let D := slopeAt (b.profile v) q
    At K M (w.amount b) w.deg (heightAt (b.profile a)) (heightAt (b.profile v))
      x z (heightAt (b.profile v) q + (x-q)*D) D := by
  dsimp only
  have v₁ := ok
  simp only [valid,Bool.and_eq_true] at v₁
  have z₁ := Shift.frac v₁.1.1.1.1.1.1.2 s.c
  have z₂ := Shift.frac v₁.1.1.1.1.1.2 s.c
  intro l hl
  have a₁ := cell_bound (show (0:ℝ) ≤ M by positivity)
    (mul_nonneg hl (Nat.cast_nonneg (α:=ℝ) K)) ht
    (show -(-s.right.val s.c) - s.right.int s.c ∈ Icc (0:ℝ) 1 by rwa [neg_neg])
    z₂ (by ring : (s.idx b i:ℝ)+t-s.right.val s.c=(s.idx b i:ℝ)+t+ -s.right.val s.c)
    (by ring : s.left.val s.c-s.right.val s.c=(-s.right.val s.c)+s.left.val s.c)
    (cell ha hv hr hw ok hi hl)
  linarith only [a₁]

end
end TestBlock
end Prophet58.Support

