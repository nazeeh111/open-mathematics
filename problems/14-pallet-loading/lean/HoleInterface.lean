import HoleAudit

/- Interface compositions for the independent review. -/
namespace PalletLoading.Hole
open Grids

variable {W H a b x y n t A B : ℕ}

/-- The specific value returned by the executable search is usable.
    All three objects use the same site. -/
theorem returned_solution (ha : 0<a) (hb : 0<b)
    (area : W*H=n*(a*b)+1) (choice : locate W H a b = some t) :
    t<W ∧ t<H ∧ Weighted W H a b t t ∧ Avoid W H a b n t t ∧
      Mosaic W H a b t t 8 := by
  obtain ⟨g,hx,hy⟩ := locate_sound ha hb choice
  have p := g.integral.avoid ha hb hx hy area
  exact ⟨hx,hy,(weighted_real ha hb hx hy area).mpr p,p,g⟩

/-- A normalized decision has a genuine raw packing and small certificate.
    The false branch outside the normalized area condition asserts nothing. -/
theorem raw_equivalence (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    single A B a b n = true ↔
    spare A B a b n ∧ RealPacks A B a b n ∧ Cert A B a b 8 (n*(a*b)) := by
  constructor
  · intro h
    obtain ⟨w,r⟩ := (single_iff ha hb hn).mp h
    exact ⟨w,r,single_certificate ha hb h⟩
  · rintro ⟨w,r,_⟩
    exact (single_iff ha hb hn).mpr ⟨w,r⟩

example : single 11 11 4 6 4=true := by
  rw [single_iff (by decide : 0<4) (by decide : 0<6) (by decide : 0<4),
    normalize_gcd (by decide : 0<4)]
  have p : Position 5 5 2 3 2 2 := by decide
  have g := p.mosaic (by decide) (by decide) (by decide)
  have h : RealPacks 5 5 2 3 4 :=
    (g.cert (n:=4) (by decide) (by decide) (by decide)).sound (by decide) (by decide)
  exact ⟨by decide,h⟩

example : single 11 11 6 8 2≠true := by
  rw [Ne,single_iff (by decide : 0<6) (by decide : 0<8) (by decide : 0<2),
    normalize_gcd (by decide : 0<6)]
  intro h
  have p : RealPacks 5 5 3 4 2 := h.2
  obtain ⟨x,y,hx,hy,g⟩ := from_packing p (by decide)
  obtain ⟨l,r,_,_,s,t⟩ := necessary (by decide) (by decide) hx hy (by decide) g.fractional
  unfold Sign at s t
  omega
example : single 11 11 4 6 3=false := by decide
example : single 1 1 1 2 0=true := by decide
example : single 1 1 0 1 1=true := by decide
example : fixed 1 1 6 8 0 0=true := by decide
example : locate 1 1 6 8=none := by decide

#print axioms returned_solution
#print axioms raw_equivalence

/-- Read real items as open rectangles so side or corner contact is legal. -/
def inOpen (x y w h p q : ℝ) : Prop := x<p ∧ p<x+w ∧ y<q ∧ q<y+h

theorem geometric {x y w h u v r s : ℝ} (hw : 0<w) (hh : 0<h) (hr : 0<r) (hs : 0<s) :
    (∀ p q, inOpen x y w h p q → ¬inOpen u v r s p q) ↔
    x+w≤u ∨ u+r≤x ∨ y+h≤v ∨ v+s≤y := by
  constructor
  · intro no
    by_contra bad
    push_neg at bad
    have horizontal : max x u < min (x+w) (u+r) := by
      apply max_lt <;> apply lt_min <;> linarith
    have vertical : max y v < min (y+h) (v+s) := by
      apply max_lt <;> apply lt_min <;> linarith
    obtain ⟨p,lp,rp⟩ := exists_between horizontal
    obtain ⟨q,lq,rq⟩ := exists_between vertical
    rw [max_lt_iff] at lp lq
    rw [lt_min_iff] at rp rq
    exact no p q ⟨lp.1,rp.1,lq.1,rq.1⟩ ⟨lp.2,rp.2,lq.2,rq.2⟩
  · rintro (e|e|e|e) p q ⟨h₁,h₂,h₃,h₄⟩ ⟨h₅,h₆,h₇,h₈⟩ <;> linarith

def OriginalBoard (A B a b n : ℕ) : Prop :=
  ∃ w h : Fin n → ℤ, (∀ i, (w i=a ∧ h i=b) ∨ (w i=b ∧ h i=a)) ∧
    ∃ X Y : Fin n → ℝ,
      (∀ i, 0≤X i ∧ 0≤Y i ∧ X i+w i≤A ∧ Y i+h i≤B) ∧
      ∀ i j, i≠j → ∀ p q, inOpen (X i) (Y i) (w i) (h i) p q →
        ¬ inOpen (X j) (Y j) (w j) (h j) p q

theorem real_question (ha : 0<a) (hb : 0<b) :
    OriginalBoard A B a b n ↔ RealPacks A B a b n := by
  unfold OriginalBoard RealPacks Fits
  simp only [Int.cast_zero,Int.cast_natCast]
  refine exists_congr fun w => exists_congr fun h => and_congr_right fun shape => ?_
  have pos (i : Fin n) : (0:ℝ)<w i ∧ (0:ℝ)<h i := by
    have hp : (0:ℤ)<w i ∧ (0:ℤ)<h i := by
      have g := shape i
      omega
    exact_mod_cast hp
  refine exists_congr fun X => exists_congr fun Y => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  exact geometric (pos i).1 (pos i).2 (pos j).1 (pos j).2

theorem original_open (ha : 0<a) (hb : 0<b) (hn : 0<n) (area : spare A B a b n) :
    OriginalBoard A B a b n ↔ single A B a b n=true :=
  (real_question ha hb).trans (original A B a b n ha hb hn area).1

#print axioms geometric
#print axioms original_open


def OriginalFixed (W H a b n x y : ℕ) : Prop :=
  ∃ w h : Fin n → ℕ, (∀ i, (w i=a ∧ h i=b) ∨ (w i=b ∧ h i=a)) ∧
    ∃ X Y : Fin n → ℝ,
      (∀ i, 0≤X i ∧ 0≤Y i ∧ X i+w i≤W ∧ Y i+h i≤H) ∧
      (∀ i j, i≠j → ∀ p q, inOpen (X i) (Y i) (w i) (h i) p q →
        ¬ inOpen (X j) (Y j) (w j) (h j) p q) ∧
      (∀ i p q, inOpen (X i) (Y i) (w i) (h i) p q → ¬ inOpen x y 1 1 p q)

theorem weighted_open (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H)
    (area : W*H=n*(a*b)+1) :
    Weighted W H a b x y ↔ OriginalFixed W H a b n x y := by
  rw [weighted_real ha hb hx hy area]
  symm
  unfold OriginalFixed Avoid
  simp only [Nat.cast_add,Nat.cast_one]
  refine exists_congr fun w => exists_congr fun h => and_congr_right fun shape => ?_
  have pos (i : Fin n) : (0:ℝ)<w i ∧ (0:ℝ)<h i := by
    have hp : 0<w i ∧ 0<h i := by
      have g := shape i
      omega
    exact_mod_cast hp
  refine exists_congr fun X => exists_congr fun Y => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
    exact geometric (pos i).1 (pos i).2 (pos j).1 (pos j).2
  · refine forall_congr' fun i => ?_
    exact geometric (pos i).1 (pos i).2 zero_lt_one zero_lt_one

#print axioms weighted_open

end PalletLoading.Hole
