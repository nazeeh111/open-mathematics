import SamplePeaks
import ThreeSquares
import Normalize

/-! An interval obstruction across the ends of a run of column residues.
The height admits two bands and three further long sides plus three units. -/
namespace PalletLoading.Arc
open Finset Lines Grids Samples Peaks

variable {n j X Y i W : ℕ} {Z : Fin n → Box}

private theorem f : Support 148 18 29 3 5 25 := by intro u v h; omega
private theorem g : Support 148 18 29 2 3 16 := by intro u v h; omega

private theorem totals {U : Bool → ℕ} (p : Leg (131+522*j) 148 18 29 X Y U)
    (t : X+Y=37+148*j) :
    X=20+90*j ∧ Y=17+58*j ∧ U true=13+36*j ∧ U false=8+36*j := by
  have a := p.shape true _ _ _ (by simp [mult]; omega) f
  have b := p.shape true _ _ _ (by simp [mult]; omega) g
  have c := p.shape false _ _ _ (by simp [mult]; omega) f
  have d := p.shape false _ _ _ (by simp [mult]; omega) g
  have e := p.bound
  have mc : (131+522*j)%29=15 := by omega
  have dc : (131+522*j)/29=4+18*j := by omega
  simp only [mc,dc,size,Bool.false_eq_true,if_true,if_false] at a b c d e
  have lo : 19+90*j ≤ X := by omega
  have hi : X ≤ 24+90*j := by omega
  have opt : X=19+90*j ∨ X=20+90*j ∨ X=21+90*j ∨ X=22+90*j ∨
      X=23+90*j ∨ X=24+90*j := by omega
  rcases opt with h|h|h|h|h|h <;> omega

private def cap (j i : ℕ) : ℕ := 8+36*j+(if i<15 then 5 else 0)

private theorem near (P : Good Z (131+522*j) 148 18 29)
    (t : n=37+148*j) :
    total Z 29=20+90*j ∧
    (∀ i, i<29 → uses Z (131+522*j) 18 29 i ≤ cap j i) ∧
    (∑ i ∈ range 29, (cap j i - uses Z (131+522*j) 18 29 i))=1 := by
  obtain ⟨x,y,h,l⟩ := totals (profile P (by decide) (by decide))
    ((P.tile_total (by decide)).trans t)
  have mc : (131+522*j)%29=15 := by omega
  have u (i : ℕ) (lt : i<29) : uses Z (131+522*j) 18 29 i ≤ cap j i := by
    by_cases e : i<15
    · have inside : i ∈ Peaks.band (131+522*j) 29 true := by simp [Peaks.band,mc,e]
      have term : uses Z (131+522*j) 18 29 i ≤ peak Z (131+522*j) 18 29 true :=
        le_sup inside
      rw [h] at term
      simp [cap,e]
      omega
    · have inside : i ∈ Peaks.band (131+522*j) 29 false := by
        simp [Peaks.band,mc,axis_mem]
        omega
      have term : uses Z (131+522*j) 18 29 i ≤ peak Z (131+522*j) 18 29 false :=
        le_sup inside
      simpa [cap,e] using term.trans_eq l
  refine ⟨x,u,?_⟩
  have all : ∑ i ∈ range 29, cap j i = 29*(8+36*j)+15*5 := by
    unfold cap
    have a : (range 29).filter (fun i => i<15) = range 15 := by
      ext i
      simp
      omega
    rw [sum_add_distrib,← sum_filter,a]
    simp
  have upd : ∑ i ∈ range 29,
      (cap j i - uses Z (131+522*j) 18 29 i + uses Z (131+522*j) 18 29 i) =
      ∑ i ∈ range 29, cap j i :=
    sum_congr rfl fun i hi => Nat.sub_add_cancel (u i (mem_range.mp hi))
  rw [sum_add_distrib,total_uses P (by decide),y,all] at upd
  omega

private theorem choose_low {r : ℕ} (P : Good Z (131+522*j) 148 18 29)
    (t : n=37+148*j) (hr : 15≤r) (hl : r≤27) :
    ∃ i, r≤i ∧ i≤r+1 ∧ uses Z (131+522*j) 18 29 i=8+36*j := by
  obtain ⟨_,u,one⟩ := near P t
  let D := fun i => cap j i - uses Z (131+522*j) 18 29 i
  have sub : ({r,r+1} : Finset ℕ) ⊆ range 29 := by
    intro i hi
    simp at hi ⊢
    omega
  have sm : ∑ i ∈ ({r,r+1} : Finset ℕ), D i ≤ ∑ i ∈ range 29, D i :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  change _ ≤ ∑ i ∈ range 29, (cap j i - uses Z (131+522*j) 18 29 i) at sm
  have a := u r (by omega)
  have b := u (r+1) (by omega)
  rw [one,sum_insert (by simp),sum_singleton] at sm
  simp [D,cap,show ¬r<15 by omega,show ¬r+1<15 by omega] at a b sm
  by_cases e : uses Z (131+522*j) 18 29 r=8+36*j
  · exact ⟨r,le_rfl,by omega,e⟩
  · exact ⟨r+1,by omega,le_rfl,by omega⟩

private theorem at_low (P : Good Z (131+522*j) 148 18 29)
    (t : n=37+148*j) (ii : 15≤i) (ib : i<29)
    (full : uses Z (131+522*j) 18 29 i=8+36*j)
    (x : ℕ) (r : x%29=i) : count Z x 18 ≤ 2 := by
  let S := cols (131+522*j) 29 i
  have he : S.card=4+18*j := by
    have w := residue_count ib (131+522*j)
    have m : (131+522*j)%29=15 := by omega
    rw [if_neg (by omega)] at w
    unfold S cols
    omega
  by_cases inside : x<131+522*j
  · have hx : x ∈ S := mem_filter.mpr ⟨by simp [axis_mem,inside],r⟩
    have sm : ∑ z ∈ S, (3*count Z z 29 + 5*count Z z 18) = ∑ _z ∈ S, 25 := by
      have H := (near P t).1
      change ∑ z ∈ S, count Z z 18 = _ at full
      have G : ∑ z ∈ S, count Z z 29 = 20+90*j := (P.count_total ib).trans H
      rw [sum_add_distrib,← mul_sum,← mul_sum,full,G,sum_const,smul_eq_mul,he]
      omega
    have per : ∀ z ∈ S, 3*count Z z 29+5*count Z z 18=25 := by
      intro z hz
      by_contra h
      exact (sum_lt_sum (s:=S) (f:=fun z => 3*count Z z 29+5*count Z z 18)
        (g:=fun _ => 25) (fun y _ => f _ _ (line P (by decide) y))
        ⟨z,hz,lt_of_le_of_ne (f _ _ (line P (by decide) z)) h⟩).ne sm
    have all : ∑ z ∈ S, count Z z 18 = ∑ _ ∈ S, 2 := by
      change ∑ z ∈ S, count Z z 18 = _ at full
      rw [full,sum_const,smul_eq_mul,he]
      omega
    have bd (y : ℕ) (hy : y ∈ S) : 2 ≤ count Z y 18 := by
      have := per y hy
      omega
    exact le_of_not_gt fun hb => (sum_lt_sum (s:=S) (f:=fun _ => 2)
      (g:=fun z => count Z z 18) bd ⟨x,hx,hb⟩).ne all.symm
  · have outside (k : Fin n) : x ∉ (Z k).xs := by
      intro bad
      have := axis_mem.mp (P.xL k bad)
      omega
    simp [count,outside]

/-- Any interval of width a containing the centre reaches the left or
right probe if the probes are at distance at most a. -/
theorem touch {x l r a : ℕ} (hx : l≤x) (xr : x≤r) (dist : r≤l+a) :
    count Z x a ≤ count Z l a + count Z r a := by
  unfold count
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Box.xs,axis_mem]
  split_ifs <;> omega

theorem exclude (j : ℕ) : ¬ RealPacks (131+522*j) 148 18 29 (37+148*j) := by
  intro pack
  obtain ⟨Z,P⟩ := integer_boxes pack
  obtain ⟨r,hr,hr',er⟩ := choose_low (r:=15) P rfl (by decide) (by decide)
  obtain ⟨l,hl,hl',el⟩ := choose_low (r:=27) P rfl (by decide) (by decide)
  have limit (x : ℕ) (e : x%29<15) : count Z x 18 ≤ 4 := by
    let t := x/29
    have rr := at_low P rfl hr (by omega) er (29*t+r) (by omega)
    have xr : x≤29*t+r := by unfold t; omega
    by_cases z : t=0
    · have zero : count Z x 18 ≤ count Z (29*t+r) 18 := by
        unfold count
        apply sum_le_sum
        intro i _
        simp only [Box.xs,axis_mem]
        split_ifs <;> omega
      omega
    · have xx : 29*(t-1)+l≤x := by unfold t at *; omega
      have ll := at_low (i:=l) P rfl (by omega) (by omega) el (29*(t-1)+l) (by omega)
      have := touch (Z:=Z) (a:=18) xx xr (by omega)
      omega
  have inside (i : ℕ) (i15 : i<15) :
      uses Z (131+522*j) 18 29 i ≤ 12+36*j := by
    have ib : i<29 := by omega
    let S := cols (131+522*j) 29 i
    have he : S.card=5+18*j := by
      have w := residue_count ib (131+522*j)
      have m : (131+522*j)%29=15 := by omega
      rw [if_pos (by omega)] at w
      unfold S cols
      omega
    have a : ∑ z ∈ S, (count Z z 29+2*count Z z 18) ≤ ∑ _ ∈ S, 9 := by
      apply sum_le_sum
      intro y hy
      have h := limit y (by rw [(mem_filter.mp hy).2]; exact i15)
      have k := line P (by decide) y
      omega
    have G : ∑ z ∈ S, count Z z 29 = 20+90*j :=
      (P.count_total ib).trans (near P rfl).1
    rw [sum_add_distrib,G,← mul_sum,sum_const,smul_eq_mul,he] at a
    change ∑ z ∈ S, count Z z 18 ≤ _
    omega
  have h : peak Z (131+522*j) 18 29 true ≤ 12+36*j := by
    unfold peak
    apply Finset.sup_le
    intro i hi
    have m : (131+522*j)%29=15 := by omega
    simp [Peaks.band,m] at hi
    exact inside i hi
  have := (totals (profile P (by decide) (by decide)) (P.tile_total (by decide))).2.2.1
  omega

private def start : List Box :=
  [⟨0,0,58,144⟩,⟨58,0,72,145⟩]

private theorem lower (j : ℕ) : RealPacks (131+522*j) 148 18 29 (36+148*j) := by
  have a : ∀ p ∈ start, Aligned 18 29 p := by simp [start,Aligned]
  have b : ∀ p ∈ start, Within 131 148 p := by simp [start,Within]
  have c : start.Pairwise Apart := by simp [start,List.pairwise_cons,Apart]
  have t : Cert 131 148 18 29 2 (36*522) := list_cert _ a b c
  let l : Box := ⟨0,0,522*j,90⟩
  let h : Box := ⟨0,0,522*j,58⟩
  have r₁ : Aligned 18 29 l := Or.inr ⟨dvd_mul_of_dvd_left (by decide) _,show 18 ∣ 90 by decide⟩
  have r₂ : Aligned 18 29 h := Or.inl ⟨dvd_mul_of_dvd_left (by decide) _,show 29 ∣ 58 by decide⟩
  have s₁ : Within (522*j) 90 l := by simp [l,Within]
  have s₂ : Within (522*j) 58 h := by simp [h,Within]
  have d := t.next ((one l r₁ s₁).above (one h r₂ s₂))
  have eq : 36*522+(l.w*l.h+h.w*h.h)=(36+148*j)*(18*29) := by
    dsimp [h,l]
    omega
  rw [eq] at d
  exact d.sound (by decide) (by decide)

theorem sharp (j n : ℕ) : RealPacks (131+522*j) 148 18 29 n ↔ n≤36+148*j := by
  refine ⟨fun pack => ?_,fun h => restrict (lower j) h⟩
  by_contra! high
  exact exclude j (restrict pack (by omega))

theorem original (A B a b n j g : ℕ) (hg : 0<g) (da : g ∣ a) (db : g ∣ b)
    (w : A/g=131+522*j) (h : B/g=148) (x : a/g=18) (y : b/g=29) :
    RealPacks A B a b n ↔ n≤36+148*j := by
  rw [normalize_factor hg da db,w,h,x,y]
  exact sharp j n

#print axioms touch
#print axioms exclude
#print axioms sharp
#print axioms original
end PalletLoading.Arc
