import HoleCriterion
import HoleRod

/-! The one-vacancy criterion with either tile order and all positive
sides. A fixed vacancy allows a nonnegative fractional exact cover
if and only if a tiling by at most eight rectangular grids exists. -/

namespace PalletLoading.Hole
open Lines Grids

variable {W H a b x y n t : ℕ}

def Legal (W H a b x y : ℕ) : Prop :=
  x<W ∧ y<H ∧
  (if a=1 then Sign b W H x y
   else if b=1 then Sign a W H x y
   else (W=1 ∧ H=1) ∨ a.Coprime b ∧ Position W H a b x y)

instance {m : ℕ} : Decidable (Sign m W H x y) := by
  unfold Sign
  infer_instance

def fixed (W H a b x y : ℕ) : Bool :=
  decide (x<W ∧ y<H) &&
    (if a=1 then decide (Sign b W H x y)
     else if b=1 then decide (Sign a W H x y)
     else decide ((W=1 ∧ H=1) ∨ a.Coprime b ∧ Position W H a b x y))

theorem fixed_eq : fixed W H a b x y=true ↔ Legal W H a b x y := by
  unfold fixed Legal
  split_ifs <;> simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem fixed_needed (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H)
    (h : Fractional a b (mask W H x y)) : fixed W H a b x y=true := by
  rw [fixed_eq]
  refine ⟨hx,hy,?_⟩
  split
  · subst a
    exact rod_sign hb hx hy h
  split
  · subst b
    exact rod_sign ha hx hy h.exchange
  have big : 1<a := by omega
  have long : 1<b := by omega
  exact (prescribed big long hx hy).mp ((lifting big long hx hy).mp h)

theorem fixed_grids (ha : 0<a) (hb : 0<b) (h : fixed W H a b x y=true) :
    Mosaic W H a b x y 8 := by
  rw [fixed_eq] at h
  obtain ⟨hx,hy,g⟩ := h
  split at g
  · subst a
    exact rod_mosaic hb hx hy g
  split at g
  · subst b
    exact (rod_mosaic ha hx hy g).exchange
  have big : 1<a := by omega
  have long : 1<b := by omega
  exact (eight big long hx hy).mp ((prescribed big long hx hy).mpr g).fractional

theorem fixed_iff (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H) :
    Integral a b (mask W H x y) ↔ fixed W H a b x y=true :=
  ⟨fun h => fixed_needed ha hb hx hy h.fractional,fun h => (fixed_grids ha hb h).integral⟩

theorem grids_iff (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H) :
    Fractional a b (mask W H x y) ↔ Mosaic W H a b x y 8 :=
  ⟨fun h => fixed_grids ha hb (fixed_needed ha hb hx hy h),fun g => g.integral.fractional⟩

theorem fractional_iff (ha : 0<a) (hb : 0<b) (hx : x<W) (hy : y<H) :
    Fractional a b (mask W H x y) ↔ Integral a b (mask W H x y) :=
  ⟨fun h => ((grids_iff ha hb hx hy).mp h).integral,Integral.fractional⟩

/-- A diagonal site for a single gap and a positive target. -/
def locate (W H a b : ℕ) :=
  if a=1 then rodSite W H b
  else if b=1 then rodSite W H a
  else site W H a b

theorem locate_sound (ha : 0<a) (hb : 0<b) (h : locate W H a b=some t) :
    Mosaic W H a b t t 8 ∧ t<W ∧ t<H := by
  unfold locate at h
  split at h
  · subst a
    exact rod_sound hb h
  split at h
  · subst b
    exact ⟨(rod_sound ha h).1.exchange,(rod_sound ha h).2⟩
  obtain ⟨cop,p⟩ := site_sound h
  have c := p.mosaic (by omega) (by omega) cop
  obtain ⟨_,r,_,u,_⟩ := p
  exact ⟨c,by omega,by omega⟩

theorem locate_complete (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (area : W*H=n*(a*b)+1) (fit : RealPacks W H a b n) :
    ∃ t, locate W H a b=some t := by
  obtain ⟨x,y,hx,hy,p⟩ := from_packing fit area
  unfold locate
  split
  · subst a
    exact rod_complete hb hx hy (rod_sign hb hx hy p.fractional)
  split
  · subst b
    exact rod_complete ha hx hy (rod_sign ha hx hy p.fractional.exchange)
  exact found_site (by omega) (by omega) hn area fit

theorem locate_cert (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+1)
    (h : (locate W H a b).isSome=true) : Cert W H a b 8 (n*(a*b)) := by
  cases e : locate W H a b with
  | none => rw [e] at h; contradiction
  | some t =>
    obtain ⟨g,hx,hy⟩ := locate_sound ha hb e
    exact g.cert hx hy area

theorem locate_iff (ha : 0<a) (hb : 0<b) (hn : 0<n) (area : W*H=n*(a*b)+1) :
    RealPacks W H a b n ↔ (locate W H a b).isSome=true := by
  constructor
  · intro fit
    obtain ⟨t,e⟩ := locate_complete ha hb hn area fit
    rw [e]
    rfl
  exact fun h => (locate_cert ha hb area h).sound ha hb

#print axioms fixed_iff
#print axioms grids_iff
#print axioms fractional_iff
#print axioms locate_sound
#print axioms locate_cert
#print axioms locate_iff
end PalletLoading.Hole
