import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
A slab contains columns 0,..,n. The edge with index k+1 joins k to k+1.
A positive input length h means columns 0,..,h-1 have already been reached.
An absent residue forbids every change. Signed offsets allow either orientation.
-/

namespace PalletLoading.Strands

def cut (p : ℤ) (c : Option ℤ) (k : ℕ) : Prop :=
  match c with
  | none => False
  | some r => (k : ℤ) ≡ r [ZMOD p]

def stretch (n : ℕ) (p : ℤ) (c : Option ℤ) (h : ℕ) : ℕ :=
  if h = 0 then 0 else
  match c with
  | none => n + 1
  | some r => min (n+1) (h + ((r-h) % p).toNat)

theorem stretch_empty (n : ℕ) (p : ℤ) (c : Option ℤ) :
    stretch n p c 0 = 0 := by simp [stretch]

theorem stretch_le (n : ℕ) (p : ℤ) (c : Option ℤ) (h : ℕ) :
    stretch n p c h ≤ n + 1 := by
  cases c <;> simp [stretch] <;> split <;> omega

theorem le_stretch {n h : ℕ} (p : ℤ) (c : Option ℤ) (hh : h ≤ n+1) :
    h ≤ stretch n p c h := by
  cases c <;> simp [stretch] <;> split <;> omega

theorem stretch_boundary {n h : ℕ} {p : ℤ} {c : Option ℤ} (hp : 0 < p)
    (hpos : 0 < stretch n p c h) (hstop : stretch n p c h ≤ n) :
    cut p c (stretch n p c h) := by
  by_cases hx : h = 0
  · simp [hx, stretch] at hpos
  cases c with
  | none => simp [stretch, hx] at hstop
  | some r =>
    have hs : stretch n p (some r) h = h + ((r-h) % p).toNat := by
      simp only [stretch, if_neg hx] at hstop ⊢
      omega
    rw [hs]
    change (↑(h + ((r-h) % p).toNat) : ℤ) ≡ r [ZMOD p]
    rw [Nat.cast_add, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
    have ht := (Int.mod_modEq (r-h) p).add_left (h : ℤ)
    simpa using ht

theorem stretch_open {n h k : ℕ} {p : ℤ} {c : Option ℤ} (hp : 0 < p)
    (hk : h ≤ k) (hs : k < stretch n p c h) : ¬cut p c k := by
  intro hc
  by_cases hx : h = 0
  · simp [hx, stretch] at hs
  cases c with
  | none => exact hc
  | some r =>
    change (k : ℤ) ≡ r [ZMOD p] at hc
    have eq : (r-h) % p = ((k : ℤ)-h) % p :=
      hc.symm.sub (Int.ModEq.refl h)
    have con := Int.ediv_add_emod ((k : ℤ)-h) p
    have hn := Int.mul_nonneg hp.le (Int.ediv_nonneg (show 0 ≤ (k : ℤ)-h by omega) hp.le)
    simp only [stretch, if_neg hx, eq] at hs
    omega

/-- The actual residue in the reader, parametrized by a modular inverse.
    Modulo one any inverse representative satisfies the stated identity. -/
def crt (a b x y inv : ℤ) : ℤ :=
  (x + b * (((y-x) * inv) % a)) % (a*b)

theorem crt_iff {a b x y inv t : ℤ} (cop : a.natAbs.Coprime b.natAbs)
    (hi : b * inv ≡ 1 [ZMOD a]) :
    t ≡ crt a b x y inv [ZMOD a*b] ↔ t ≡ x [ZMOD b] ∧ t ≡ y [ZMOD a] := by
  let d := ((y-x) * inv) % a
  have h0 : crt a b x y inv ≡ x + b * d [ZMOD a*b] := Int.mod_modEq _ _
  have ha : x + b*d ≡ y [ZMOD a] := by
    have h1 : b*d ≡ b * ((y-x)*inv) [ZMOD a] := (Int.mod_modEq _ _).mul_left b
    rw [show b * ((y-x)*inv) = (b*inv)*(y-x) by ring] at h1
    have h2 := (h1.trans (hi.mul_right (y-x))).add_left x
    simpa using h2
  have hb : x + b*d ≡ x [ZMOD b] := by
    have h1 : b*d ≡ 0 [ZMOD b] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right b d)
    simpa using h1.add_left x
  constructor
  · intro ht
    obtain ⟨ta,tb⟩ := (Int.modEq_and_modEq_iff_modEq_mul cop).mpr (ht.trans h0)
    exact ⟨tb.trans hb, ta.trans ha⟩
  · rintro ⟨tb,ta⟩
    exact ((Int.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨ta.trans ha.symm,tb.trans hb.symm⟩).trans h0.symm

def fromLeft (l : ℤ) (c : Option ℤ) : Option ℤ := c.map (fun r => r-l)

def fromRight (r : ℤ) (c : Option ℤ) : Option ℤ := c.map (fun d => r+1-d)

theorem fromLeft_cut {l p d : ℤ} {k : ℕ} :
    cut p (fromLeft l (some d)) k ↔ (l + k) ≡ d [ZMOD p] := by
  change (k : ℤ) ≡ d-l [ZMOD p] ↔ _
  constructor
  · intro h
    simpa using h.add_left l
  · intro h
    simpa using h.sub (Int.ModEq.refl l)

/-- Reflection of the physical edge indexed by k. -/
theorem reflect_cut {l p : ℤ} {n k : ℕ} (c : Option ℤ) (hk : k ≤ n+1) :
    cut p (fromRight (l+n) c) (n+1-k) ↔ cut p (fromLeft l c) k := by
  cases c with
  | none => exact Iff.rfl
  | some d =>
    change (↑(n+1-k) : ℤ) ≡ l+n+1-d [ZMOD p] ↔ (k : ℤ) ≡ d-l [ZMOD p]
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      show (l + n + 1 - d) - (↑(n+1-k) : ℤ) = -(d-l-k) by omega]
    exact Int.dvd_neg

/-- Converting a positive length back to the reader's last inclusive column. -/
theorem forward_formula {l p d : ℤ} {n h : ℕ} (hp : 0 < p) (hh : h ≠ 0) :
    l + (stretch n p (fromLeft l (some d)) h : ℤ) - 1 =
      min (l+n) ((l+h-1) + (d-(l+h-1)-1) % p) := by
  rw [show fromLeft l (some d) = some (d-l) by rfl]
  simp only [stretch, if_neg hh]
  have hn := Int.emod_nonneg (d-l-h) hp.ne'
  rw [show d-(l+h-1)-1 = d-l-h by omega]
  omega

/-- Converting a positive length back to the reader's first inclusive column. -/
theorem backward_formula {l p d : ℤ} {n h : ℕ} (hp : 0 < p) (hh : h ≠ 0) :
    (l+n) - (stretch n p (fromRight (l+n) (some d)) h : ℤ) + 1 =
      max l (((l+n)-h+1) - (((l+n)-h+1)-d) % p) := by
  rw [show fromRight (l+n) (some d) = some (l+n+1-d) by rfl]
  simp only [stretch, if_neg hh]
  have hn := Int.emod_nonneg (l+n+1-d-h) hp.ne'
  rw [show ((l+n)-h+1)-d = l+n+1-d-h by omega]
  omega

theorem vacancy_formula {p : ℤ} {n h : ℕ} (hh : h ≠ 0) :
    stretch n p none h = n+1 := by simp [stretch,hh]

end PalletLoading.Strands
