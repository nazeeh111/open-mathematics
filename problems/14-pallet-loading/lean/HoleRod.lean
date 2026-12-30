import HoleWheel
import HoleArrays

/-! A unit tile side permits boundary holes. The other modulus alone
decides every prescribed mask, and two candidate residues suffice. -/

namespace PalletLoading.Hole
open Lines Grids

variable {a b W H x y t : ℕ}

theorem Fractional.exchange {S : Finset Cell} (f : Fractional a b S) : Fractional b a S := by
  obtain ⟨I,g,P,c,q⟩ := f
  exact ⟨I,g,P,c,fun i => (q.shape i).symm,q.inside,q.nonneg,q.full⟩

theorem Mosaic.exchange (h : Mosaic W H a b x y 8) : Mosaic W H b a x y 8 := by
  obtain ⟨I,g,P,c,w,q,r,s⟩ := h
  exact ⟨I,g,P,c,w,fun i => (q i).symm,r,s⟩

private theorem band (q : Pair b x y) : Cert (x+1) y 1 b 2 ((x+1)*y) := by
  have h : Aligned 1 b ⟨0,0,x+1,y⟩ := by
    rcases q with ⟨_,d⟩|⟨d,_⟩
    · exact Or.inl ⟨one_dvd _,d⟩
    · exact Or.inr ⟨d,one_dvd _⟩
  exact (one _ h (by simp [Within])).weaken (by decide) le_rfl

private theorem other (q : Pair b x y) : Cert y (x+1) 1 b 2 (y*(x+1)) := by
  rw [mul_comm y]
  exact (band q).turn

theorem rod_mosaic (hb : 0<b) (hx : x<W) (hy : y<H) (s : Sign b W H x y) :
    Mosaic W H 1 b x y 8 := by
  let R := W-x-1
  let U := H-y-1
  have w : W=x+1+R := by unfold R; omega
  have h : H=y+1+U := by unfold U; omega
  have pairs : Pair b x y ∧ Pair b y R ∧ Pair b R U ∧ Pair b U x := by
    rcases eq_or_lt_of_le (show 1≤b from hb) with e|gt
    · rw [← e]
      simp [Pair]
    · exact s.pairs gt w h
  obtain ⟨p,q,r,l⟩ := pairs
  exact wheel w h (band p) (other q) (band r) (other l)

theorem rod_sign (hb : 0<b) (hx : x<W) (hy : y<H)
    (f : Fractional 1 b (mask W H x y)) : Sign b W H x y := by
  rcases eq_or_lt_of_le (show 1≤b from hb) with e|gt
  · rw [← e]
    unfold Sign
    right
    omega
  obtain ⟨I,g,P,c,q⟩ := f
  exact q.sign hx hy gt (.inr rfl)

def fitsRod (W H b t : ℕ) := t<W ∧ t<H ∧ Sign b W H t t

instance : Decidable (fitsRod W H b t) := by unfold fitsRod Sign; infer_instance

def rodSite (W H b : ℕ) : Option ℕ :=
  if fitsRod W H b 0 then some 0
  else if fitsRod W H b (b-1) then some (b-1)
  else none

theorem rod_sound (hb : 0<b) (h : rodSite W H b=some t) :
    Mosaic W H 1 b t t 8 ∧ t<W ∧ t<H := by
  have z : fitsRod W H b t := by
    unfold rodSite at h
    split at h
    · exact (Option.some.inj h) ▸ (by assumption : fitsRod W H b 0)
    split at h
    · exact (Option.some.inj h) ▸ (by assumption : fitsRod W H b (b-1))
    · contradiction
  exact ⟨rod_mosaic hb z.1 z.2.1 z.2.2,z.1,z.2.1⟩

theorem rod_complete (hb : 0<b) (hx : x<W) (hy : y<H) (s : Sign b W H x y) :
    ∃ t, rodSite W H b=some t := by
  unfold rodSite
  split
  · exact ⟨0,rfl⟩
  rename_i bad
  have valid : fitsRod W H b (b-1) := by
    rcases s with ⟨f,g,_,_⟩|⟨f,g,u,v⟩
    · exact (bad ⟨by omega,by omega,Or.inl ⟨f,g,Nat.zero_mod _,Nat.zero_mod _⟩⟩).elim
    have l := Nat.mod_le x b
    have r := Nat.mod_le y b
    exact ⟨by omega,by omega,Or.inr ⟨f,g,by rw [Nat.mod_eq_of_lt (by omega : b-1<b)]; omega,
      by rw [Nat.mod_eq_of_lt (by omega : b-1<b)]; omega⟩⟩
  rw [if_pos valid]
  exact ⟨_,rfl⟩

#print axioms rod_mosaic
#print axioms rod_sign
#print axioms rod_sound
#print axioms rod_complete
end PalletLoading.Hole
