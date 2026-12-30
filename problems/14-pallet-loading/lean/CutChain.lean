import ChainGeometry
import CutData
import CutWeights

/-! A chain with unrestricted fillings, using the geometric definition.
Both exclusions are derived from the coordinates themselves. In the
first side order each gap pays for a backwards horizontal displacement
modulo b. In the second it pays for the vertical advance. -/

namespace PalletLoading.Cuts
open Chains Grids Finset Lines

variable {b r W H n l : ℕ}

/-- Every gap has its own arbitrary real packing. Positive fillings
are allowed only in proper gaps. The count can be truncated. -/
inductive ChainLeaf (b W H n : ℕ) : Prop
  | make {l : ℕ} (D : Layout W H l)
      (sides : D.Divisibility 3 b ∨ D.Divisibility b 3)
      (m : Fin l → ℕ)
      (packs : ∀ i, RealPacks (D.gap i).w (D.gap i).h 3 b (m i))
      (proper : ∀ i, 0<m i → 0<area (D.gap i) ∧ area (D.gap i)<W*H)
      (count : n*(3*b)+(∑ i, area (D.gap i))≤W*H+(∑ i, m i)*(3*b))

theorem ChainLeaf.sound (c : ChainLeaf b W H n) (s : Side b) :
    RealPacks W H 3 b n := by
  obtain ⟨D,h,m,p,_,v⟩ := c
  exact D.fill h (by decide) s.pos m p v

private theorem flip_pack {U V : ℕ} (p : RealPacks U V 3 b n) : RealPacks V U 3 b n := by
  rw [real_iff_nat] at p ⊢
  obtain ⟨w,h,x,y,o,f,g⟩ := p
  refine ⟨h,w,y,x,?_,fun i => (f i).symm,?_⟩
  · intro i
    rcases o i with a|a
    · exact Or.inr a.symm
    · exact Or.inl a.symm
  · intro i j ne
    have := g i j ne
    omega

theorem ChainLeaf.transpose (c : ChainLeaf b W H n) : ChainLeaf b H W n := by
  obtain ⟨D,h,m,p,proper,v⟩ := c
  have a (i) : area (D.transpose.gap i)=area (D.gap i) := mul_comm _ _
  refine ChainLeaf.make D.transpose ?_ m (fun i => flip_pack (p i)) ?_ ?_
  · rcases h with t|t
    · exact Or.inr (D.transpose_div t)
    · exact Or.inl (D.transpose_div t)
  · intro i hi
    rw [a,mul_comm H W]
    exact proper i hi
  · rw [mul_comm H W]
    simpa only [a] using v

private structure Target (b W H r : ℕ) : Prop where
  side : Side b
  high : H=3*b+r
  wb : W%b=1
  three : W%3=1
  low : r+2≤b
  rem : r%3=2

private structure Costs (b r : ℕ) (D : Layout W H l) (m L : Fin l → ℕ) : Prop where
  pack : ∀ i, RealPacks (D.gap i).w (D.gap i).h 3 b (m i)
  area : ∀ i, (D.gap i).w*(D.gap i).h=m i*(3*b)+L i
  sum : (∑ i, L i)≤r

variable {D : Layout W H l} {m L : Fin l → ℕ}

private theorem Costs.le (g : Costs b r D m L) (i : Fin l) : L i≤r :=
  (single_le_sum (f:=L) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans g.sum

private theorem Costs.less (g : Costs b r D m L) {i j : Fin l}
    (ne : i≠j) (hj : 0<L j) : L i<r := by
  have le : (∑ v ∈ ({i,j} : Finset (Fin l)), L v) ≤ ∑ v, L v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne] at le
  have := g.sum
  omega

private theorem periods {u : ℕ} (div : b∣u) (small : u<4*b) :
    u=0 ∨ u=b ∨ u=2*b ∨ u=3*b := by
  obtain ⟨j,rfl⟩ := div
  have f : j<4 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b bad
    omega
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with s|s|s|s <;> rw [s] <;> omega

private theorem ceiling (D : Layout W H l) (i : Fin (l+1)) : D.w i ≤ H :=
  (D.wm (Fin.le_last i)).trans_eq D.w_last

private theorem right (D : Layout W H l) (i : Fin (l+1)) : D.q i ≤ W :=
  (D.qm (Fin.le_last i)).trans_eq D.q_last

private theorem first_height (f : Target b W H r) (d : D.Divisibility 3 b)
    (i : Fin (l+1)) : D.w i=D.z i+(b+r) := by
  have h := ceiling D i
  have := D.zw i
  have := f.high
  have := f.low
  have := f.rem
  have := f.side.residue
  have := Nat.mod_eq_zero_of_dvd (d.y i)
  have := periods (dvd_add (d.z i) (d.w i)) (by omega)
  omega

/-- The middle advance b would give a gap of height r with width
at least two. If the advance is 2b its gap has height b-r. -/
private theorem first_step (f : Target b W H r) (d : D.Divisibility 3 b)
    (g : Costs b r D m L) (i : Fin l) :
    (D.z i.castSucc=D.z i.succ ∧ (D.gap i).h=b+r ∧
      D.p i.succ=D.q i.castSucc+(D.gap i).w) ∨
    (D.z i.castSucc<D.z i.succ ∧ 0<L i ∧ (D.gap i).w≤L i ∧
      D.p i.succ+(D.gap i).w=D.q i.castSucc) := by
  have big := f.side.big
  have rb := f.low
  have rem := f.rem
  have := f.side.residue
  have := f.high
  have := f.three
  have := right D i.castSucc
  have := ceiling D i.succ
  have := Nat.mod_eq_zero_of_dvd (d.p i.succ)
  have := Nat.mod_eq_zero_of_dvd (d.q i.castSucc)
  have hh := first_height f d i.castSucc
  have := first_height f d i.succ
  have := D.zm (show i.castSucc≤i.succ from Nat.le_succ _)
  have := D.sign i
  have h := periods (Nat.dvd_sub (d.z i.succ) (d.z i.castSucc)) (by omega)
  have le := g.le i
  rcases (show D.z i.succ=D.z i.castSucc ∨ D.z i.succ=D.z i.castSucc+b ∨
      D.z i.succ=D.z i.castSucc+2*b by omega) with z|z|z
  · left
    simp only [Layout.gap]
    omega
  · have ht : (D.gap i).h=r := by simp only [Layout.gap];omega
    have wd : 2≤(D.gap i).w := by simp only [Layout.gap];omega
    have c := thin_cost f.side (g.pack i) (g.area i) (by omega)
    rw [ht,rem] at c
    by_cases u : (D.gap i).w<b
    · rw [Nat.mod_eq_of_lt u] at c
      have := Nat.mul_le_mul_right r wd
      omega
    · omega
  · have ht : (D.gap i).h=b-r := by simp only [Layout.gap];omega
    have wd : 0<(D.gap i).w ∧ D.p i.succ+(D.gap i).w=D.q i.castSucc := by
      simp only [Layout.gap]
      omega
    have c := (thin_cost f.side (g.pack i) (g.area i) (by omega)).2
    rw [show (D.gap i).h%3=2 by omega] at c
    right
    omega

private theorem pay_zero {u v n e : ℕ} (s : Side b) (small : r<b)
    (eq : v=b+r) (p : RealPacks u v 3 b n) (a : u*v=n*(3*b)+e) (lt : e<r) :
    ∃ k t : ℕ, k≤e ∧ u+k=b*t := by
  have h := bar_cost s p a
  have hv : v%b=r := by rw [eq,add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt small]
  rw [bar,hv,min_le_iff] at h
  have q := Nat.div_add_mod u b
  by_cases m : u%b=0
  · exact ⟨0,u/b,by omega,by omega⟩
  have bound : b-u%b≤e := by
    have := Nat.le_mul_of_pos_left r (show 0<u%b by omega)
    have := Nat.le_mul_of_pos_right (b-u%b) (show 0<b-r by omega)
    omega
  have := Nat.mod_lt u s.pos
  refine ⟨b-u%b,u/b+1,bound,?_⟩
  rw [mul_add,mul_one]
  omega

private theorem first_impossible (f : Target b W H r) (d : D.Divisibility 3 b)
    (g : Costs b r D m L) : False := by
  have rb := f.low
  have hr := f.high
  have last := first_height f d (Fin.last l)
  rw [D.w_last] at last
  have jump : ∃ i : Fin l, D.z i.castSucc<D.z i.succ := by
    by_contra! no
    have h : (∑ i : Fin l, D.z i.succ)≤∑ i : Fin l, D.z i.castSucc :=
      sum_le_sum (fun i _ => no i)
    have tel := (Fin.sum_univ_castSucc D.z).symm.trans (Fin.sum_univ_succ D.z)
    rw [D.z_zero] at tel
    omega
  obtain ⟨j,hj⟩ := jump
  have cost : 0<L j := by have := first_step f d g j; omega
  have shift (i : Fin l) :
      ∃ k t : ℕ, k≤L i ∧ D.p i.succ+k=D.p i.castSucc+b*t := by
    obtain ⟨v,eq⟩ := d.x i.castSucc
    have p := D.pq i.castSucc
    rcases first_step f d g i with ⟨step,ht,w⟩|⟨_,_,fit,w⟩
    · have ne : i≠j := by intro e; subst i; omega
      obtain ⟨k,t,lo,size⟩ := pay_zero f.side (by omega) ht (g.pack i) (g.area i)
        (g.less ne cost)
      exact ⟨k,v+t,lo,by rw [mul_add];omega⟩
    · exact ⟨_,v,fit,by omega⟩
  choose k t le off using shift
  have bound := (sum_le_sum (s:=univ) fun i _ => le i).trans g.sum
  have row : (∑ i : Fin l, (D.p i.succ+k i))=∑ i : Fin l, (D.p i.castSucc+b*t i) :=
    sum_congr rfl (fun i _ => off i)
  simp only [sum_add_distrib,← mul_sum] at row
  have tel := (Fin.sum_univ_castSucc D.p).symm.trans (Fin.sum_univ_succ D.p)
  rw [D.p_zero] at tel
  obtain ⟨v,e⟩ := d.x (Fin.last l)
  have top := D.pq (Fin.last l)
  rw [D.q_last] at e top
  have div : b∣W+∑ i, k i := ⟨v+∑ i, t i,by rw [mul_add];omega⟩
  have z := Nat.mod_eq_zero_of_dvd div
  rw [Nat.add_mod,f.wb,Nat.mod_eq_of_lt (show (∑ i, k i)<b by omega),
    Nat.mod_eq_of_lt (show 1+(∑ i, k i)<b by omega)] at z
  omega

private theorem second_height (f : Target b W H r) (d : D.Divisibility b 3)
    (i : Fin (l+1)) : D.w i=D.z i+2*b := by
  have h := ceiling D i
  have := D.zw i
  have := f.high
  have := f.low
  have := f.rem
  have := f.side.residue
  have := Nat.mod_eq_zero_of_dvd (d.z i)
  have := Nat.mod_eq_zero_of_dvd (d.w i)
  have := periods (d.y i) (by omega)
  omega

/-- In the other order, every gap pays for the full vertical advance. -/
private theorem second_step (f : Target b W H r) (d : D.Divisibility b 3)
    (g : Costs b r D m L) (i : Fin l) :
    D.z i.succ≤D.z i.castSucc+L i := by
  have rb := f.low
  have := f.high
  have := f.side.residue
  have := Nat.mod_eq_zero_of_dvd (d.z i.succ)
  have := Nat.mod_eq_zero_of_dvd (d.z i.castSucc)
  have := second_height f d i.castSucc
  have := second_height f d i.succ
  have := ceiling D i.succ
  have := D.sign i
  have := D.zm (show i.castSucc≤i.succ from Nat.le_succ _)
  let v := D.z i.succ-D.z i.castSucc
  have hv : (D.gap i).h+v=2*b ∧ v%3=0 := by
    simp only [Layout.gap,v]
    omega
  have hw : D.q i.castSucc+(D.gap i).w=D.p i.succ := by
    simp only [Layout.gap]
    omega
  have x : D.q i.castSucc%b=1 := by
    obtain ⟨k,z⟩ := d.q i.castSucc
    have := right D i.castSucc
    have e := f.wb
    rw [show W=D.q i.castSucc+b*k by omega,Nat.add_mul_mod_self_left] at e
    exact e
  have wr : (D.gap i).w%b=b-1 := by
    have h := residues f.side.pos (D.q i.castSucc) (D.gap i).w
    rw [hw,x,Nat.mod_eq_zero_of_dvd (d.p i.succ)] at h
    omega
  have low := g.le i
  have lt : v<b := by
    by_contra! high
    have short : (D.gap i).h<b := by omega
    have cap := (thin_cost f.side (g.pack i) (g.area i) short).2
    rw [show (D.gap i).h%3=2 by omega] at cap
    have := Nat.mod_le (D.gap i).w b
    omega
  have mult : b∣(D.gap i).w+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,wr,Nat.mod_eq_of_lt (show 1<b by omega),
      Nat.sub_add_cancel (show 1≤b by omega),Nat.mod_self]
  have m₁ : L i + (D.gap i).h ≡ 0 [MOD b] := by
    have q := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left mult (D.gap i).h)
    rw [add_mul,one_mul,g.area i,add_assoc,← mul_assoc (m i),add_comm (m i*3*b),
      Nat.add_mul_mod_self_right] at q
    exact q.trans (Nat.zero_mod _).symm
  have m₂ : v + (D.gap i).h ≡ 0 [MOD b] := by
    rw [add_comm,hv.1]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b 2)
  have eq : L i%b=v%b := Nat.ModEq.add_right_cancel' _ (m₁.trans m₂.symm)
  rw [Nat.mod_eq_of_lt (show L i<b by omega),Nat.mod_eq_of_lt lt] at eq
  unfold v at eq
  omega

private theorem second_impossible (f : Target b W H r) (d : D.Divisibility b 3)
    (g : Costs b r D m L) : False := by
  have last := second_height f d (Fin.last l)
  rw [D.w_last] at last
  have row : (∑ i : Fin l, D.z i.succ) ≤ ∑ i : Fin l, (D.z i.castSucc+L i) :=
    sum_le_sum fun i _ => second_step f d g i
  rw [sum_add_distrib] at row
  have tel := (Fin.sum_univ_castSucc D.z).symm.trans (Fin.sum_univ_succ D.z)
  rw [D.z_zero] at tel
  have := f.high
  have := g.sum
  have := f.side.pos
  omega

theorem ChainLeaf.closed (c : ChainLeaf b W H n) (s : Side b) {r : ℕ}
    (a : W*H=n*(3*b)+r) : Closed b W H n r := by
  refine ⟨c.sound s,a,?_⟩
  intro J w h rem low
  have big := s.big
  have wb : W%b=1 := by
    rw [w,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have f : Target b W H r := ⟨s,h,wb,by rw [w,mul_assoc];omega,by omega,rem⟩
  obtain ⟨D,div,m,packs,_,count⟩ := c
  let L := fun i => area (D.gap i)-m i*(3*b)
  have each (i) : area (D.gap i)=m i*(3*b)+L i := by
    have p := Regions.upper (packs i) s.pos
    dsimp only [L,area]
    omega
  have total : (∑ i, area (D.gap i))= (∑ i, m i)*(3*b)+∑ i, L i := by
    simp_rw [each]
    rw [sum_add_distrib,← sum_mul]
  have g : Costs b r D m L := ⟨packs,each,by omega⟩
  rcases div with div|div
  · exact first_impossible f div g
  · exact second_impossible f div g

#print axioms ChainLeaf.sound
#print axioms ChainLeaf.transpose
#print axioms ChainLeaf.closed
end PalletLoading.Cuts
