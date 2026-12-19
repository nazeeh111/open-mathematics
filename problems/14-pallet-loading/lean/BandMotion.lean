import BandFronts

/-! Rearranging a stack into the two phases of one rectangular gap.
The same proof applies to incoming and outgoing fronts. -/
namespace PalletLoading.Fronts
open Grids Regions Lines

variable {a b h x y c p e f z : ℕ} {u v s t : Front} {r : Bool}

def Link (r : Bool) (a b : ℕ) (u v : Front) : Prop :=
  if r then Span a b v u 0 else Span a b u v 0

def Lead (r : Bool) (x y d : ℕ) : Prop :=
  if r then y+d ≤ x else x+d ≤ y

theorem Link.same (u : Front) : Link r a b u u := by
  cases r <;> exact Span.same u

theorem Link.above (j : Link r a b u v) (k : Link r a b s t) :
    Link r a b (u++s) (v++t) := by
  cases r <;> simp only [Link,Bool.false_eq_true,if_false,if_true] at *
  · exact j.stack k
  · exact j.stack k

theorem Link.next (j : Link r a b u v) (k : Link r a b v t) :
    Link r a b u t := by
  cases r <;> simp only [Link,Bool.false_eq_true,if_false,if_true] at *
  · exact j.concat k
  · exact k.concat j

theorem Link.wide (d : a ∣ h) (le : Lead r x y 0) (eq : x ≡ y [MOD b]) :
    Link r a b (col x h) (col y h) := by
  cases r
  · exact Span.wide d le eq
  · exact Span.wide d le eq.symm

theorem Link.tall (d : b ∣ h) (le : Lead r x y 0) (eq : x ≡ y [MOD a]) :
    Link r a b (col x h) (col y h) := by
  cases r
  · exact Span.tall d le eq
  · exact Span.tall d le eq.symm

theorem Link.free (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (d : a*b ∣ h) (le : Lead r x y (a*b)) :
    Link r a b (col x h) (col y h) := by
  cases r
  · exact Span.free ha hb cop d le
  · exact Span.free ha hb cop d le

theorem flat_swap (q h k : ℕ) :
    col q h ++ col q k = col q k ++ col q h := by
  rw [join_col,join_col,add_comm]

/-- Horizontal early and late heights followed by vertical early and late heights. -/
structure Bands where
  he : ℕ
  hl : ℕ
  ve : ℕ
  vl : ℕ

def Bands.fits (d : Bands) (a b : ℕ) : Prop :=
  a ∣ d.he ∧ a ∣ d.hl ∧ b ∣ d.ve ∧ b ∣ d.vl

def Bands.early (d : Bands) := d.he+d.ve
def Bands.late (d : Bands) := d.hl+d.vl

def Bands.anchor (d : Bands) (a b B x c f : ℕ) : Front :=
  col (B+x%b) d.he ++ col (B+(x+c)%b) d.hl ++
  col (B+x%a) d.ve ++ col (B+(x+c)%a) d.vl ++ col B f

structure Timing (a b B x c q y : ℕ) (r : Bool) : Prop where
  he : Lead r (B+x%b) x 0
  hl : Lead r (B+(x+c)%b) q 0
  ve : Lead r (B+x%a) q 0
  vl : Lead r (B+(x+c)%a) y 0
  h1 : Lead r q y 0
  v0 : Lead r q x 0
  last : Lead r y (x+c) 0
  extra : Lead r B y (a*b)
  early : Lead r y x (a*b)
  late : Lead r B (x+c) (a*b)
  Qb : q ≡ x+c [MOD b]
  Qa : q ≡ x [MOD a]
  Yb : y ≡ x+c [MOD b]
  Ya : y ≡ x+c [MOD a]

theorem phase_mod {m B : ℕ} (h : m ∣ B) (i : ℕ) :
    B+i%m ≡ i [MOD m] := by
  simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd h]

theorem arrange {q B : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (bb : a*b ∣ B) {d : Bands} (fit : d.fits a b)
    (ee : a*b ∣ e) (ff : a*b ∣ f) (time : Timing a b B x c q y r) :
    Link r a b (d.anchor a b B x c (e+f))
      (col x (d.early+e) ++ col (x+c) (d.late+f)) := by
  have ma := phase_mod (dvd_trans (dvd_mul_right a b) bb)
  have mb := phase_mod (dvd_trans (dvd_mul_left b a) bb)
  obtain ⟨he,hl,ve,vl⟩ := fit
  have fir := Link.wide he time.he (mb x)
  have sec := Link.wide hl time.hl ((mb (x+c)).trans time.Qb.symm)
  have thi := Link.tall ve time.ve ((ma x).trans time.Qa.symm)
  have fou := Link.tall vl time.vl ((ma (x+c)).trans time.Ya.symm)
  have fre := Link.free ha hb cop ee time.extra
  have las := Link.free ha hb cop ff time.late
  have mid := sec.above thi
  rw [flat_swap q d.hl d.ve] at mid
  have start := (((fir.above mid).above fou).above fre).above las
  have cross := Link.wide hl time.h1 (time.Qb.trans time.Yb.symm)
  have vert := Link.tall ve time.v0 time.Qa
  have tie := (cross.above (Link.same (col y d.vl))).above (Link.same (col y e))
  rw [join_col y d.hl d.vl,flat_swap y (d.hl+d.vl) e,← join_col y d.hl d.vl] at tie
  have middle := (((Link.same (col x d.he)).above vert).above tie).above
    (Link.same (col (x+c) f))
  have endH := Link.wide hl time.last time.Yb
  have endV := Link.tall vl time.last time.Ya
  have endE := Link.free ha hb cop ee time.early
  have fin := (((Link.same (col x (d.early))).above endE).above (endH.above endV)).above
    (Link.same (col (x+c) f))
  simp only [Bands.anchor,Bands.early,Bands.late,← join_col,List.append_assoc]
    at start middle fin ⊢
  exact start.next (middle.next fin)

#print axioms arrange
end PalletLoading.Fronts
