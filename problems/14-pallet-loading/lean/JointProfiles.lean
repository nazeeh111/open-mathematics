import BandShelves

/-! Projections onto a tile orientation and their simultaneous realization.
A profile gives the phase once per unit of height. -/
namespace PalletLoading.Fronts

variable {a b H B c d m w k r : ℕ} {u v s t : Front}

def offset (B : ℕ) (u : Front) := u.map (B+·)
def profile (H : ℕ) (u v : Front) : Front :=
  u ++ v ++ col 0 (H-u.length-v.length)

theorem offset_col (B k h : ℕ) : offset B (col k h) = col (B+k) h := by
  simp [offset,col]

theorem congruent_product {x y : ℕ} (cop : a.Coprime b)
    (u : x ≡ y [MOD a]) (v : x ≡ y [MOD b]) : x ≡ y [MOD a*b] := by
  rcases le_total x y with le|le
  · exact (Nat.modEq_iff_dvd' le).mpr
      (cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' le).mp u)
        ((Nat.modEq_iff_dvd' le).mp v))
  · exact ((Nat.modEq_iff_dvd' le).mpr
      (cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' le).mp u.symm)
        ((Nat.modEq_iff_dvd' le).mp v.symm))).symm

theorem cap {t v p : ℕ} (l : t<v+p) (e : t ≡ v [MOD p]) : t≤v := by
  by_contra! h
  have q := (Nat.modEq_iff_dvd' h.le).mp e.symm
  have := Nat.le_of_dvd (show 0<t-v by omega) q
  omega

structure PairOfHeights (m w : ℕ) where
  early : ℕ
  late : ℕ
  e : early < m*w
  l : late < m*w
  own : w ∣ early
  other : w ∣ late

def word (m w c g : ℕ) (a : PairOfHeights m w) : Front :=
  col (g%m) a.early ++ col ((g+c)%m) a.late

def Action (m w H c d : ℕ) (u v : Front) : Prop :=
  ∃ (g : ℕ) (x y : PairOfHeights m w), u = word m w c g x ∧ v = word m w c g y ∧
    x.early+x.late ≡ H [MOD m] ∧ y.early+y.late ≡ H [MOD m] ∧
    x.early ≡ y.early+d [MOD m]

def pairHeights (x : PairOfHeights b a) (y : PairOfHeights a b) : Bands :=
  ⟨x.early,x.late,y.early,y.late⟩

theorem pair_fits (x : PairOfHeights b a) (y : PairOfHeights a b) :
    (pairHeights x y).fits a b := ⟨x.own,x.other,y.own,y.other⟩

theorem add_neutral {j : ℕ} (d : m ∣ j) (i : ℕ) : i+j ≡ i [MOD m] := by
  rw [add_comm]
  exact extra_mod d _

theorem joint (cop : a.Coprime b) {x : PairOfHeights b a} {y : PairOfHeights a b}
    (u : x.early+x.late ≡ H [MOD b]) (v : y.early+y.late ≡ H [MOD a]) :
    (pairHeights x y).early+(pairHeights x y).late ≡ H [MOD a*b] := by
  change (x.early+y.early)+(x.late+y.late) ≡ H [MOD a*b]
  rw [show x.early+y.early+(x.late+y.late)=x.early+x.late+(y.early+y.late) by ring]
  exact congruent_product cop ((extra_mod (dvd_add x.own x.other) _).trans v)
    ((add_neutral (dvd_add y.own y.other) _).trans u)

theorem diff (cop : a.Coprime b)
    {x j : PairOfHeights b a} {y k : PairOfHeights a b}
    (u : x.early ≡ j.early+d [MOD b]) (v : y.early ≡ k.early+d [MOD a]) :
    (pairHeights x y).early ≡ (pairHeights j k).early+d [MOD a*b] := by
  change x.early+y.early ≡ j.early+k.early+d [MOD a*b]
  apply congruent_product cop
  · rw [add_assoc]
    exact ((extra_mod x.own _).trans v).trans (extra_mod j.own _).symm
  · rw [add_right_comm]
    exact ((add_neutral y.own _).trans u).trans (add_neutral k.own _).symm

theorem marked_anchor {q r g : ℕ} (v : r ≡ g [MOD b])
    (u : r ≡ q [MOD a]) (c H : ℕ) (x : PairOfHeights b a) (y : PairOfHeights a b) :
    let L := pairHeights x y
    offset B (profile H (word b a c g x) (word a b c q y)) =
      L.anchor a b B r c (H-(L.early+L.late)) := by
  have vb := v
  have ua := u
  have vb' := vb.add_right c
  have ua' := ua.add_right c
  unfold Nat.ModEq at vb vb' ua ua'
  have sub : H-(x.early+x.late)-(y.early+y.late) =
      H-(x.early+y.early+(x.late+y.late)) := by omega
  simp [offset,profile,word,pairHeights,Bands.anchor,Bands.early,Bands.late,
    List.append_assoc,col,vb,vb',ua,ua',sub]

theorem margin {a b h : ℕ} (v : h<a*b) (dv : b ∣ h) :
    h+b ≤ a*b := by
  have tt := Nat.dvd_sub (dvd_mul_left b a) dv
  have := Nat.le_of_dvd (show 0<a*b-h by omega) tt
  omega

theorem half (x : PairOfHeights b a) (y : PairOfHeights a b) :
    (pairHeights x y).early+a+b ≤ 2*(a*b) ∧ (pairHeights x y).late+a+b ≤ 2*(a*b) := by
  have h1 := margin x.e x.own
  have h2 := margin x.l x.other
  have v1 := margin y.e y.own
  have v2 := margin y.l y.other
  rw [mul_comm b a] at h1 h2
  simp only [Bands.early,Bands.late,pairHeights]
  omega

private theorem crossBound {ee ll ff kk : ℕ}
    (ha : 0<a) (hb : 0<b)
    (high : a*b+2*conductor a b≤H) (c : d≤b)
    (top : ee+a+b≤2*(a*b) ∧ ll+a+b≤2*(a*b))
    (bot : ff+a+b≤2*(a*b) ∧ kk+a+b≤2*(a*b))
    (x : ee+ll ≡ H [MOD a*b]) (y : ff+kk ≡ H [MOD a*b])
    (q : ee ≡ ff+d [MOD a*b]) :
    ee+ll≤H ∧ ff+kk≤H ∧ ee+kk≤H+d ∧
      (ff+ll+d≤H ∨ (ee+ll=H ∧ ff+kk=H ∧ ff+ll+d=H+a*b)) := by
  have cond := small_sum ha hb
  have s := q.add_right kk
  rw [add_right_comm ff d kk] at s
  have tiny : b≤a*b := by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1≤a from ha)
  have u := cap (by omega : ee+ll<H+a*b) x
  have v := cap (by omega : ff+kk<H+a*b) y
  refine ⟨u,v,cap (by omega : ee+kk<H+d+a*b) (s.trans (y.add_right _)),?_⟩
  by_cases low : ff+ll+d ≤ H
  · exact Or.inl low
  right
  have z := q.add_right ll
  rw [add_right_comm ff d ll] at z
  have eq := z.symm.trans x
  have pp : H+a*b ≡ H [MOD a*b] := add_neutral (dvd_refl _) _
  have up := cap (by omega : ff+ll+d<H+a*b+a*b) (eq.trans pp.symm)
  have dn := cap (by omega : H+a*b<ff+ll+d+a*b) (pp.trans eq.symm)
  have h1 := cap (by omega : H<ee+ll+a*b) x.symm
  have h2 := cap (by omega : H<ff+kk+a*b) y.symm
  exact ⟨le_antisymm u h1,le_antisymm v h2,le_antisymm up dn⟩

theorem combine (ha : 0<a) (hab : a<b) (cop : a.Coprime b)
    (bb : a*b ∣ B) (cc : c≤b) (dd : d≤b) (hH : a*b+2*conductor a b≤H)
    (hor : Action b a H c d u v) (ver : Action a b H c d s t) :
    Span a b (offset B (profile H u s))
      (offset (B+7*(a*b)) (profile H v t)) (c*d) := by
  have hb : 0<b := by omega
  obtain ⟨g,x,j,rfl,rfl,h1,h2,h3⟩ := hor
  obtain ⟨q,y,k,rfl,rfl,v1,v2,v3⟩ := ver
  let z := Nat.chineseRemainder cop q g
  let r := z.val
  have r0 : r<a*b := Nat.chineseRemainder_lt_mul cop q g ha.ne' hb.ne'
  have ph : a*b ∣ B+3*(a*b) := dvd_add bb (dvd_mul_left ..)
  have z1 := (extra_mod (dvd_trans (dvd_mul_left b a) ph) r).trans z.property.2
  have z2 := (extra_mod (dvd_trans (dvd_mul_right a b) ph) r).trans z.property.1
  rw [marked_anchor z1 z2,marked_anchor z1 z2]
  have qi := joint cop h1 v1
  have qf := joint cop h2 v2
  have delta := diff cop h3 v3
  obtain ⟨small,other,p1,p2⟩ := crossBound ha hb hH dd (half x y) (half j k) qi qf delta
  rcases p2 with meets|⟨ee,ff,middle⟩
  · exact bridge ha hab cop bb cc r0 (pair_fits x y) (pair_fits j k)
      (Nat.add_sub_of_le small) (Nat.add_sub_of_le other)
      ((Nat.modEq_iff_dvd' small).mp qi) ((Nat.modEq_iff_dvd' other).mp qf)
      p1 meets delta
  · rw [ee,ff,Nat.sub_self]
    exact second_bridge ha hab cop bb cc r0 hH (pair_fits x y) (pair_fits j k)
      ee ff middle (half x y).2 (half j k).1

#print axioms combine
end PalletLoading.Fronts
