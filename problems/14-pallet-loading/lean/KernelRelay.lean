import BandMotion

/-! A list of bands defines a front relative to any full period.
All connections below work in either direction and may be padded
to any greater number of periods. -/

namespace PalletLoading.Waste.Relay
open Fronts

inductive Band where
  | wid (x : ℕ)
  | tal (x : ℕ)
  deriving DecidableEq

abbrev Bands := List Band
def front (a b x : ℕ) (w : Bands) : Front :=
  w.flatMap fun t => match t with
    | .wid i => col (x+i%b) a
    | .tal i => col (x+i%a) b

def Wide (u : List ℕ) : Bands := u.map Band.wid
def Tall (u : List ℕ) : Bands := u.map Band.tal

/-- Time is measured in whole periods. -/
def Can (a b : ℕ) (u v : Bands) (n : ℕ) : Prop :=
  ∀ x y, a*b∣x → a*b∣y → x+n*(a*b)≤y →
    Span a b (front a b x u) (front a b y v) 0

def Both (a b : ℕ) (u v : Bands) (n : ℕ) := Can a b u v n ∧ Can a b v u n

variable {a b x y m n : ℕ} {u v w : Bands}

private theorem same_phase {n i : ℕ} (hx : n∣x) (hy : n∣y) :
    x+i%n ≡ y+i%n [MOD n] :=
  (phase_mod hx i).trans (phase_mod hy i).symm

theorem Can.same (w : Bands) : Can a b w w 0 := by
  intro x y hx hy t
  simp only [zero_mul,add_zero] at t
  induction w with
  | nil => exact Span.same _
  | cons s w ih =>
    cases s with
    | wid i =>
      exact (Span.wide (dvd_refl a) (Nat.add_le_add_right t (i%b)) (same_phase
        (dvd_trans (dvd_mul_left b a) hx) (dvd_trans (dvd_mul_left b a) hy))).stack ih
    | tal i =>
      exact (Span.tall (dvd_refl b) (Nat.add_le_add_right t (i%a)) (same_phase
        (dvd_trans (dvd_mul_right a b) hx) (dvd_trans (dvd_mul_right a b) hy))).stack ih

theorem Both.same (w : Bands) : Both a b w w 0 := ⟨Can.same _,Can.same _⟩

theorem Can.pad (h : Can a b u v m) (le : m≤n) : Can a b u v n :=
  fun x y hx hy t => h x y hx hy ((Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans t)

theorem Both.pad (h : Both a b u v m) (le : m≤n) : Both a b u v n :=
  ⟨h.1.pad le,h.2.pad le⟩

theorem Can.join (h : Can a b u v m) (g : Can a b v w n) : Can a b u w (m+n) := by
  intro x y hx hy t
  rw [add_mul,← add_assoc] at t
  have div := dvd_add hx (dvd_mul_left (a*b) m)
  exact (h x _ hx div le_rfl).concat (g _ y div hy t)

theorem Both.join (h : Both a b u v m) (g : Both a b v w n) : Both a b u w (m+n) :=
  ⟨h.1.join g.1,(g.2.join h.2).pad (by omega)⟩

theorem Both.back (h : Both a b u v n) : Both a b v u n := h.symm

theorem Both.append {s t : Bands} (h : Both a b u v n) (g : Both a b s t n) :
    Both a b (u++s) (v++t) n := by
  constructor <;> intro x y hx hy f
  · simpa only [front,List.flatMap_append] using (h.1 x y hx hy f).stack (g.1 x y hx hy f)
  · simpa only [front,List.flatMap_append] using (h.2 x y hx hy f).stack (g.2 x y hx hy f)

theorem Both.left (h : Both a b u v n) (s : Bands) : Both a b (s++u) (s++v) n :=
  ((Both.same s).pad (Nat.zero_le _)).append h

theorem Both.right (h : Both a b u v n) (s : Bands) : Both a b (u++s) (v++s) n :=
  h.append ((Both.same s).pad (Nat.zero_le _))

private def CanPair (a b x y i j z : ℕ) : Prop :=
  Span a b (col (x+i%b) a) (col z a) 0 ∧ Span a b (col (x+j%a) b) (col z b) 0 ∧
  Span a b (col z a) (col (y+i%b) a) 0 ∧ Span a b (col z b) (col (y+j%a) b) 0

private theorem split_at (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (i j : ℕ)
    (hx : a*b∣x) (hy : a*b∣y) (room : x+2*(a*b)≤y) :
    ∃ z, CanPair a b x y i j z := by
  let δ := Nat.chineseRemainder cop j i
  let z := x+a*b+δ.val
  have bound : δ.val<a*b := Nat.chineseRemainder_lt_mul cop j i ha.ne' hb.ne'
  have le₁ := (Nat.mod_lt i hb).trans_le (Nat.le_mul_of_pos_left _ ha)
  have le₂ := (Nat.mod_lt j ha).trans_le (Nat.le_mul_of_pos_right _ hb)
  have top : a*b∣x+a*b := dvd_add hx dvd_rfl
  have f : z ≡ i [MOD b] := by
    have r : δ.val ≡ i [MOD b] := δ.property.2
    exact (show z ≡ δ.val [MOD b] from by
      simp [z,Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left b a) top)]).trans r
  have g : z ≡ j [MOD a] := by
    have r : δ.val ≡ j [MOD a] := δ.property.1
    exact (show z ≡ δ.val [MOD a] from by
      simp [z,Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right a b) top)]).trans r
  have w₁ := Span.wide (a:=a) (dvd_refl a) (show x+i%b≤z by unfold z; omega)
    ((phase_mod (dvd_trans (dvd_mul_left b a) hx) i).trans f.symm)
  have t₁ := Span.tall (b:=b) (dvd_refl b) (show x+j%a≤z by unfold z; omega)
    ((phase_mod (dvd_trans (dvd_mul_right a b) hx) j).trans g.symm)
  have w₂ := Span.wide (a:=a) (dvd_refl a) (show z≤y+i%b by unfold z; omega)
    (f.trans (phase_mod (dvd_trans (dvd_mul_left b a) hy) i).symm)
  have t₂ := Span.tall (b:=b) (dvd_refl b) (show z≤y+j%a by unfold z; omega)
    (g.trans (phase_mod (dvd_trans (dvd_mul_right a b) hy) j).symm)
  exact ⟨z,w₁,t₁,w₂,t₂⟩

/-- Adjacent unlike bands exchange at a common end. -/
theorem exchange (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (i j : ℕ) :
    Both a b [.wid i,.tal j] [.tal j,.wid i] 2 := by
  constructor <;> intro x y hx hy f <;>
    obtain ⟨z,w,t,w',t'⟩ := split_at ha hb cop i j hx hy f
  · have left := w.stack t
    rw [flat_swap z] at left
    simpa only [front,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      left.concat (t'.stack w')
  · have left := t.stack w
    rw [flat_swap z] at left
    simpa only [front,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      left.concat (w'.stack t')

theorem wide_run (a b x i k : ℕ) :
    front a b x (Wide (List.replicate k i))=col (x+i%b) (k*a) := by
  induction k with
  | zero => simp [front,Wide,col]
  | succ k ih =>
    simp only [List.replicate_succ,Wide,List.map_cons,front,List.flatMap_cons] at ih ⊢
    rw [ih,join_col,Nat.succ_mul,add_comm a]

theorem tall_run (a b x i k : ℕ) :
    front a b x (Tall (List.replicate k i))=col (x+i%a) (k*b) := by
  induction k with
  | zero => simp [front,Tall,col]
  | succ k ih =>
    simp only [List.replicate_succ,Tall,List.map_cons,front,List.flatMap_cons] at ih ⊢
    rw [ih,join_col,Nat.succ_mul,add_comm b]

/-- A constant run of total height ab may change its orientation and
its phase, or just its phase. -/
theorem convert (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (i j : ℕ) :
    Both a b (Wide (List.replicate b i)) (Tall (List.replicate a j)) 2 := by
  have bi := (Nat.mod_lt i hb).trans_le (Nat.le_mul_of_pos_left _ ha)
  have aj := (Nat.mod_lt j ha).trans_le (Nat.le_mul_of_pos_right _ hb)
  constructor <;> intro x y _ _ room <;>
    rw [wide_run,tall_run,mul_comm b a] <;> exact Span.free ha hb cop dvd_rfl (by omega)

#print axioms exchange
#print axioms convert
#print axioms Both.join
end PalletLoading.Waste.Relay
