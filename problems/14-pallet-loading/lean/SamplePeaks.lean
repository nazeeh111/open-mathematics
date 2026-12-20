import Samples

/-! A simultaneous projection of a real packing to the two orientation
counts and the largest sample incidences of each size, for both moduli. -/
namespace PalletLoading.Peaks
open Finset Lines Samples

variable {n W H a b i j : ℕ} {Z : Fin n → Box}

def size (W b : ℕ) (high : Bool) := W/b + if high then 1 else 0
def mult (W b : ℕ) (high : Bool) := if high then W%b else b-W%b
def band (W b : ℕ) (high : Bool) :=
  if high then range (W%b) else axis (W%b) (b-W%b)
def uses (Z : Fin n → Box) (W a b i : ℕ) := ∑ x ∈ cols W b i, count Z x a
def peak (Z : Fin n → Box) (W a b : ℕ) (high : Bool) :=
  (band W b high).sup (uses Z W a b)

structure Leg (W H a b X Y : ℕ) (U : Bool → ℕ) : Prop where
  bound : a*Y ≤ (b-W%b)*U false + W%b*U true
  shape : ∀ (h : Bool) (d p L : ℕ), 0 < mult W b h →
    Support H a b d p L → d*X + p*U h ≤ size W b h * L

def Couple (W H a b X Y : ℕ) : Prop :=
  ∃ U V, Leg W H a b X Y U ∧ Leg H W a b Y X V ∧
    ∀ h k, 0 < mult W b h → 0 < mult H b k →
      U h + V k ≤ size W b h * size H b k

theorem total_hits (g : Good Z W H a b) :
    ∑ x ∈ axis 0 W, count Z x a = a*total Z a := by
  unfold count total
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (Z i).w=a
  · have eq : (axis 0 W).filter (fun x => x ∈ (Z i).xs) = (Z i).xs := by
      ext x
      exact ⟨fun k => (mem_filter.mp k).2,fun k => mem_filter.mpr ⟨g.xL i k,k⟩⟩
    simp only [h,and_true,if_true,← sum_filter,eq,sum_const,smul_eq_mul,mul_one]
    simp [Box.xs,h]
  · simp [h]

theorem total_uses (g : Good Z W H a b) (hb : 0<b) :
    ∑ i ∈ range b, uses Z W a b i = a*total Z a := by
  unfold uses cols res
  simp_rw [sum_filter]
  rw [sum_comm,← total_hits g]
  exact sum_congr rfl fun x _ => by simp [sum_ite_eq,Nat.mod_lt _ hb]

private theorem pick {h : Bool} (Z : Fin n → Box) (a : ℕ) (hb : 0<b)
    (pos : 0 < mult W b h) :
    ∃ i, i<b ∧ (cols W b i).card=size W b h ∧ uses Z W a b i=peak Z W a b h := by
  have non : (band W b h).Nonempty := by
    rw [← card_pos]
    cases h <;> simpa [band,mult] using pos
  obtain ⟨i,hi,hv⟩ := exists_mem_eq_sup (band W b h) non (uses Z W a b)
  have mr := Nat.mod_lt W hb
  have ib : i<b := by
    cases h <;> simp [band,axis_mem] at hi <;> omega
  refine ⟨i,ib,?_,hv.symm⟩
  have q := residue_count ib W
  unfold cols
  cases h <;> simp [band,axis_mem] at hi
  · rw [if_neg (by omega)] at q
    simp [size]
    omega
  · rw [if_pos hi] at q
    simp [size]
    omega

theorem profile (g : Good Z W H a b) (ne : a≠b) (hb : 0<b) :
    Leg W H a b (total Z b) (total Z a) (peak Z W a b) := by
  constructor
  · have low : range b = axis (W%b) (b-W%b) ∪ range (W%b) := by
      have := Nat.mod_lt W hb
      ext x
      simp [axis_mem]
      omega
    have dis : Disjoint (axis (W%b) (b-W%b)) (range (W%b)) := by
      rw [disjoint_left]
      intro x hx hy
      exact (not_lt.mpr (axis_mem.mp hx).1) (mem_range.mp hy)
    have part (h : Bool) : ∑ i ∈ band W b h, uses Z W a b i ≤
        mult W b h * peak Z W a b h := by
      calc
        _ ≤ ∑ _i ∈ band W b h, peak Z W a b h :=
          sum_le_sum fun _ hi => le_sup hi
        _ = _ := by cases h <;> simp [band,mult]
    rw [← total_uses g hb,low,sum_union dis]
    exact Nat.add_le_add (part false) (part true)
  · intro h d p L pos s
    obtain ⟨i,lt,eq,pk⟩ := pick Z a hb pos
    have e : (∑ x ∈ cols W b i, (d*count Z x b + p*count Z x a)) ≤
        ∑ _ ∈ cols W b i, L := sum_le_sum fun x _ => s _ _ (line g ne x)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,eq] at e
    rw [← pk,← g.count_total lt]
    exact e

theorem couple (g : Good Z W H a b) (ne : a≠b) (hb : 0<b) :
    Couple W H a b (total Z b) (total Z a) := by
  have gf : Good (flipped Z) H W a b := g.flip
  have v := profile gf ne hb
  have eq : total (flipped Z) b = total Z a := by
    have := orientation g ne
    have := g.tile_total ne
    omega
  have e : total (flipped Z) a = total Z b := by
    have := gf.tile_total ne
    have := g.tile_total ne
    omega
  rw [eq,e] at v
  refine ⟨_,_,profile g ne hb,v,?_⟩
  intro h k pos pos'
  obtain ⟨i,is,ic,ip⟩ := pick Z a hb pos
  obtain ⟨j,js,jc,jp⟩ := pick (flipped Z) a hb pos'
  have q := incidence g ne is js
  rw [← ic,← jc,← ip,← jp,← q]
  unfold uses
  omega

theorem both (pack : RealPacks W H a b n) (ha : 0<a) (hab : a<b) :
    ∃ X Y, X+Y=n ∧ Couple W H a b X Y ∧ Couple W H b a Y X := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  have flip : Good Z W H b a := ⟨fun i => (g.dir i).symm,g.xL,g.yL,g.sep⟩
  exact ⟨_,_,g.tile_total hab.ne,couple g hab.ne (ha.trans hab),couple flip hab.ne' ha⟩

#print axioms profile
#print axioms couple
#print axioms both
end PalletLoading.Peaks
