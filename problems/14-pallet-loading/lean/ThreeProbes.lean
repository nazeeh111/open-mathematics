import SamplePeaks
import ThreeSquares
import Normalize

/-! Two missing layers. For a putative last tile, equality at the
column supports forces odd ordinary counts. Three probes contradict
these counts. All widths use integral grids and allow real placements. -/
namespace PalletLoading.ThreeProbes
open Finset Lines Grids Samples Peaks

variable {n j i X Y : ℕ} {Z : Fin n → Box}

private theorem f : Support 115 7 17 2 5 33 := by intro u v h; omega
private theorem g : Support 115 7 17 1 2 16 := by intro u v h; omega

set_option maxHeartbeats 1400000 in
private theorem totals {U : Bool → ℕ} (p : Leg (164+119*j) 115 7 17 X Y U)
    (t : X+Y=158+115*j) :
    X=130+98*j ∧ Y=28+17*j ∧ U true=14+7*j ∧ U false=7+7*j := by
  have a := p.shape true _ _ _ (by simp [mult]; omega) f
  have b := p.shape false _ _ _ (by simp [mult]; omega) f
  have c := p.shape false _ _ _ (by simp [mult]; omega) g
  have e := p.bound
  have mc : (164+119*j)%17=11 := by omega
  have dc : (164+119*j)/17=9+7*j := by omega
  simp only [mc,dc,size,Bool.false_eq_true,if_true,if_false] at a b c e
  have lo : 118+98*j ≤ X := by omega
  have hi : X ≤ 130+98*j := by omega
  have opt : X=118+98*j ∨
      X=119+98*j ∨
      X=120+98*j ∨
      X=121+98*j ∨
      X=122+98*j ∨
      X=123+98*j ∨
      X=124+98*j ∨
      X=125+98*j ∨
      X=126+98*j ∨
      X=127+98*j ∨
      X=128+98*j ∨
      X=129+98*j ∨
      X=130+98*j := by omega
  rcases opt with z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

private def cap (j i : ℕ) : ℕ := 7+7*j+(if i<11 then 7 else 0)

private theorem tight (P : Good Z (164+119*j) 115 7 17)
    (t : n=158+115*j) :
    total Z 17=130+98*j ∧
    ∀ i, i<17 → uses Z (164+119*j) 7 17 i = cap j i := by
  obtain ⟨x,y,h,l⟩ := totals (profile P (by decide) (by decide))
    ((P.tile_total (by decide)).trans t)
  have mc : (164+119*j)%17=11 := by omega
  have u (i : ℕ) (lt : i<17) : uses Z (164+119*j) 7 17 i ≤ cap j i := by
    by_cases e : i<11
    · have inside : i ∈ Peaks.band (164+119*j) 17 true := by simp [Peaks.band,mc,e]
      have term : uses Z (164+119*j) 7 17 i ≤ peak Z (164+119*j) 7 17 true :=
        le_sup inside
      rw [h] at term
      simp [cap,e]
      omega
    · have inside : i ∈ Peaks.band (164+119*j) 17 false := by
        simp [Peaks.band,mc,axis_mem]
        omega
      have term : uses Z (164+119*j) 7 17 i ≤ peak Z (164+119*j) 7 17 false :=
        le_sup inside
      simpa [cap,e] using term.trans_eq l
  refine ⟨x,fun i lt => ?_⟩
  have all : ∑ i ∈ range 17, cap j i = 17*(7+7*j)+11*7 := by
    unfold cap
    have a : (range 17).filter (fun i => i<11) = range 11 := by
      ext i
      simp
      omega
    rw [sum_add_distrib,← sum_filter,a]
    simp
  by_contra bad
  have e := sum_lt_sum (s:=range 17) (f:=uses Z (164+119*j) 7 17) (g:=cap j)
    (fun r hr => u r (mem_range.mp hr))
    ⟨i,mem_range.mpr lt,lt_of_le_of_ne (u i lt) bad⟩
  rw [total_uses P (by decide),y,all] at e
  omega

private theorem lines (P : Good Z (164+119*j) 115 7 17)
    (t : n=158+115*j) (x : ℕ) (hx : x<164+119*j) :
    if x%17<11 then 2*count Z x 17+5*count Z x 7=33
    else count Z x 17+2*count Z x 7=16 := by
  let i := x%17
  let S := cols (164+119*j) 17 i
  have ib : i<17 := Nat.mod_lt x (by decide)
  have hx' : x ∈ S := mem_filter.mpr ⟨by simp [axis_mem,hx],rfl⟩
  obtain ⟨h,u⟩ := tight P t
  have vert : ∑ z ∈ S, count Z z 7 = cap j i := u i ib
  have hor : ∑ z ∈ S, count Z z 17 = 130+98*j := (P.count_total ib).trans h
  have size : S.card = 9+7*j+(if i<11 then 1 else 0) := by
    have h := residue_count ib (164+119*j)
    rw [show (164+119*j)%17=11 by omega,show (164+119*j)/17=9+7*j by omega] at h
    unfold S cols
    split_ifs at h ⊢ <;> omega
  have sat (d p F : ℕ) (f' : Support 115 7 17 d p F)
      (eq : d*(130+98*j)+p*cap j i = S.card*F) :
      d*count Z x 17+p*count Z x 7=F := by
    apply Classical.byContradiction
    intro bad
    have w : (∑ z ∈ S, (d*count Z z 17+p*count Z z 7)) < ∑ _z ∈ S, F := sum_lt_sum (s:=S) (f:=fun z => d*count Z z 17+p*count Z z 7)
      (g:=fun _ => F) (fun z _ => f' _ _ (line P (by decide) z))
      ⟨x,hx',lt_of_le_of_ne (f' _ _ (line P (by decide) x)) bad⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum,hor,vert,sum_const,smul_eq_mul] at w
    exact w.ne eq
  by_cases e : i<11
  · rw [if_pos e]
    apply sat _ _ _ f
    rw [size]
    simp [cap,e]
    omega
  · rw [if_neg e]
    have a := sat _ _ _ g (by rw [size]; simp [cap,e]; omega)
    simpa using a

private lemma low (P : Good Z (164+119*j) 115 7 17)
    (t : n=158+115*j) (x : ℕ) (h : 11 ≤ x%17) : count Z x 7 ≤ 1 := by
  by_cases e : x<164+119*j
  · have q := lines P t x e
    rw [if_neg (not_lt.mpr h)] at q
    have := line P (by decide) x
    omega
  · have outside (k : Fin n) : x ∉ (Z k).xs := by
      intro bad
      have := axis_mem.mp (P.xL k bad)
      omega
    simp [count,outside]

set_option maxHeartbeats 1400000 in
private lemma probes (P : Good Z (164+119*j) 115 7 17)
    (t : n=158+115*j) (p : ℕ) (hp : p<10+7*j) :
    count Z (17*p) 7 + count Z (17*p+7) 7 ≤ count Z (17*p+4) 7 + 1 := by
  have right := low P t (17*p+11) (by omega)
  have lef : (if p=0 then 0 else count Z (17*p-1) 7) ≤ 1 := by
    by_cases q : p=0
    · simp [q]
    · rw [if_neg q]
      apply low P t
      omega
  have touch : count Z (17*p) 7 + count Z (17*p+7) 7 ≤ count Z (17*p+4) 7 +
      (if p=0 then 0 else count Z (17*p-1) 7) + count Z (17*p+11) 7 := by
    have v : (if p=0 then 0 else count Z (17*p-1) 7) =
        ∑ k : Fin n, if p≠0 ∧ 17*p-1 ∈ (Z k).xs ∧ (Z k).w=7 then 1 else 0 := by
      by_cases eq : p=0 <;> simp [count,eq]
    rw [v]
    unfold count
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    by_cases eq : (Z k).w=7
    · simp only [eq,and_true,Box.xs,axis_mem]
      split_ifs <;> omega
    · simp [eq]
  have z := lines P t (17*p) (by omega)
  have a := lines P t (17*p+7) (by omega)
  have b := lines P t (17*p+4) (by omega)
  rw [if_pos (by omega)] at a b z
  omega

private lemma series (P : Good Z (164+119*j) 115 7 17)
    (t : n=158+115*j) (i : ℕ) (hi : i<11) :
    ∑ p ∈ range (10+7*j), count Z (17*p+i) 7 = 14+7*j := by
  have eq : cols (164+119*j) 17 i =
      (range (10+7*j)).image (fun p => 17*p+i) := by
    ext x
    simp [cols,res,axis_mem]
    constructor
    · intro h
      exact ⟨x/17,by omega,by omega⟩
    · rintro ⟨p,h,rfl⟩
      omega
  have sm := (tight P t).2 i (by omega)
  unfold uses at sm
  rw [eq,sum_image (by intro p _ q _ e; omega)] at sm
  simp [cap,hi] at sm
  omega

theorem exclude (j : ℕ) : ¬RealPacks (164+119*j) 115 7 17 (158+115*j) := by
  intro pack
  obtain ⟨Z,P⟩ := integer_boxes pack
  have h := sum_le_sum (s:=range (10+7*j)) (fun p hp => probes P rfl p (mem_range.mp hp))
  rw [sum_add_distrib,sum_add_distrib] at h
  have e := series P rfl 0 (by decide)
  simp only [add_zero] at e
  rw [e,series P rfl 7 (by decide),series P rfl 4 (by decide),sum_const,
    card_range,smul_eq_mul,mul_one] at h
  omega

private def start : List Box :=
  [⟨0,17,34,14⟩,⟨28,0,136,14⟩,⟨0,31,68,14⟩,⟨62,14,102,14⟩,
   ⟨0,0,28,17⟩,⟨34,14,28,17⟩,⟨68,28,91,17⟩,⟨0,45,28,68⟩,⟨28,45,136,70⟩]

set_option maxHeartbeats 1000000 in
private theorem lower (j : ℕ) : RealPacks (164+119*j) 115 7 17 (157+115*j) := by
  have a : ∀ p ∈ start, Aligned 7 17 p := by simp [start,Aligned]
  have b : ∀ p ∈ start, Within 164 115 p := by simp [start,Within]
  have c : start.Pairwise Apart := by simp [start,List.pairwise_cons,Apart]
  have t : Cert 164 115 7 17 9 (157*119) := list_cert _ a b c
  let l : Box := ⟨0,0,119*j,98⟩
  let h : Box := ⟨0,0,119*j,17⟩
  have r₁ : Aligned 7 17 l := Or.inr ⟨dvd_mul_of_dvd_left (by decide) _,show 7 ∣ 98 by decide⟩
  have r₂ : Aligned 7 17 h := Or.inl ⟨dvd_mul_of_dvd_left (by decide) _,show 17 ∣ 17 by decide⟩
  have s₁ : Within (119*j) 98 l := by simp [l,Within]
  have s₂ : Within (119*j) 17 h := by simp [h,Within]
  have d := t.next ((one l r₁ s₁).above (one h r₂ s₂))
  have eq : 157*119+(l.w*l.h+h.w*h.h)=(157+115*j)*(7*17) := by
    dsimp [h,l]
    omega
  rw [eq] at d
  exact d.sound (by decide) (by decide)

theorem sharp (j n : ℕ) : RealPacks (164+119*j) 115 7 17 n ↔ n≤157+115*j := by
  refine ⟨fun pack => ?_,fun h => restrict (lower j) h⟩
  by_contra! high
  exact exclude j (restrict pack (by omega))

theorem original (A B a b n j g : ℕ) (hg : 0<g) (da : g ∣ a) (db : g ∣ b)
    (w : A/g=164+119*j) (h : B/g=115) (x : a/g=7) (y : b/g=17) :
    RealPacks A B a b n ↔ n≤157+115*j := by
  rw [normalize_factor hg da db,w,h,x,y]
  exact sharp j n

#print axioms exclude
#print axioms sharp
#print axioms original
end PalletLoading.ThreeProbes
