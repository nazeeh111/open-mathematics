import FiveBlockFamily
import PhaseCounts

/-! The two boundary cases of the unrestricted count.
At the area bound, each of two residue classes modulo three has a column
meeting three vertical tiles. Their losses exclude r = 2. For J = 1 the
two columns are forced so close that horizontal tiles cannot fit between
them in the required numbers. No hypothesis on cuts is used. -/

namespace PalletLoading.FiveBlockFamily
open Finset Lines Grids Samples Phases

variable {b d J W H r n x : ℕ} {Z : Fin n → Box}

/-- At the area bound the vacancies project to the first r row residues
in column residue zero. This follows by comparing the two possible
products of residue classes with the total waste. -/
theorem vacancy_support (g : Good Z W H 3 b) (big : 3<b)
    (w : W%b=1) (h : H%b=r) (small : r≤b-2) (area : W*H=n*(3*b)+r) :
    shadow b (missing Z W H) = axis 0 1 ×ˢ axis 0 r := by
  have le : (shadow b (missing Z W H)).card ≤ r :=
    card_image_le.trans (g.waste area).le
  rcases g.blocks (Or.inr rfl) (by omega) with sub|sub
  · rw [upperBlock,w,h] at sub
    exact (eq_of_subset_of_card_le sub (by simpa using le)).symm
  · have e := (card_le_card sub).trans le
    rw [lowerBlock,card_product,axis_card,axis_card,w,h] at e
    have z : b-1 ≤ (b-1)*(b-r) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Each allowed pair of residues occurs exactly once. -/
theorem vacancy_table (g : Good Z W H 3 b) (big : 3<b)
    (w : W%b=1) (h : H%b=r) (small : r≤b-2) (area : W*H=n*(3*b)+r)
    (i j : ℕ) :
    tab (missing Z W H) b i j = if i=0 ∧ j<r then 1 else 0 := by
  have loc := vacancy_support g big w h small area
  have card : (shadow b (missing Z W H)).card=(missing Z W H).card := by
    rw [loc,card_product,axis_card,axis_card,one_mul,g.waste area]
  have inj : Set.InjOn (fun z : ℕ × ℕ => (z.1%b,z.2%b)) (missing Z W H) :=
    card_image_iff.mp card
  have hit : (i,j) ∈ shadow b (missing Z W H) ↔ i=0 ∧ j<r := by
    rw [loc,mem_product,axis_mem,axis_mem]
    omega
  unfold tab
  split
  · rename_i ok
    obtain ⟨p,hp,e⟩ := mem_image.mp (hit.mpr ok)
    refine card_eq_one.mpr ⟨p,?_⟩
    ext z
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hx,hy⟩
      exact inj hz hp ((Prod.ext hx hy).trans e.symm)
    · rintro rfl
      exact ⟨hp,Prod.mk.inj e⟩
  · rename_i no
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨mem,hx,hy⟩ := mem_filter.mp hz
    exact no (hit.mp (mem_image.mpr ⟨z,mem,Prod.ext hx hy⟩))

/-- Each full column has two vertical tiles. -/
private theorem ordinary (g : Good Z W (3*b+r) 3 b) (big : 3<b)
    (bmod : b%3=1) (rmod : r%3=2) (small : r≤b-2)
    (loc : shadow b (missing Z W (3*b+r)) = axis 0 1 ×ˢ axis 0 r)
    (hx : x<W) (nz : x%b≠0) :
    count Z x 3=2 ∧ 3*count Z x b=b+r := by
  have free : ∀ y ∈ axis 0 (3*b+r), (x,y) ∉ missing Z W (3*b+r) := by
    intro y _ hy
    have mem : (x%b,y%b) ∈ shadow b (missing Z W (3*b+r)) :=
      mem_image.mpr ⟨(x,y),hy,rfl⟩
    rw [loc,mem_product,axis_mem] at mem
    omega
  have eq := g.full (axis_mem.mpr (by omega)) free
  rw [g.by_width big.ne] at eq
  have cap : count Z x 3 < 4 := by
    by_contra! bad
    have := Nat.mul_le_mul_left b bad
    omega
  rcases (show count Z x 3=0 ∨ count Z x 3=1 ∨ count Z x 3=2 ∨ count Z x 3=3 by omega)
    with v|v|v|v <;> rw [v] at eq <;> omega

private theorem sample_size {u k i : ℕ} (hi : 0<i) (top : i<u) :
    (res u i (axis 0 (u*k+1))).card=k := by
  have e := residue_count top (u*k+1)
  have m : (u*k+1)%u=1 := by
    rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have q : (u*k+1)/u=k := by
    rw [add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
  rw [m,q,if_neg (by omega : ¬i<1)] at e
  omega

/-- Sampling columns of residue one modulo b counts all horizontal tiles.
Subtracting gives the vertical count. -/
theorem orientation_counts (g : Good Z (3*J*b+1) (3*b+r) 3 b)
    (big : 3<b) (bmod : b%3=1) (rmod : r%3=2) (small : r≤b-2)
    (size : n=J*(3*b+r)+1) :
    total Z b=J*(b+r) ∧ total Z 3=2*(J*b)+1 := by
  have w : (3*J*b+1)%b=1 := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have h : (3*b+r)%b=r := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have loc := vacancy_support g big w h small (by rw [size,area_identity])
  have cols : (res b 1 (axis 0 (3*J*b+1))).card=3*J := by
    rw [mul_comm (3*J) b]
    exact sample_size (by decide) (by omega)
  have horiz : total Z b=J*(b+r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [← g.count_total (show 1<b by omega),mul_sum]
    have each (x : ℕ) (hx : x ∈ res b 1 (axis 0 (3*J*b+1))) :
        3*count Z x b=b+r := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      rw [axis_mem] at h₁
      exact (ordinary g big bmod rmod small loc (by omega) (by omega)).2
    rw [sum_congr rfl each,sum_const,smul_eq_mul,cols]
    ring
  refine ⟨horiz,?_⟩
  have t := (g.tile_total big.ne).trans size
  rw [horiz,show J*(3*b+r)+1=J*(b+r)+(2*(J*b)+1) by ring] at t
  exact Nat.add_left_cancel t

/-- Each nonzero class modulo three needs a column with three vertical
tiles, because the average number is strictly greater than two. -/
private theorem crowded (g : Good Z (3*J*b+1) (3*b+r) 3 b)
    (v : total Z 3=2*(J*b)+1) (i : ℕ) (hi : 0<i) (lt : i<3) :
    ∃ x, x<3*J*b+1 ∧ x%3=i ∧ 3≤count Z x 3 := by
  by_contra! none
  have cap : total Z 3 ≤ ∑ _ ∈ res 3 i (axis 0 (3*J*b+1)), 2 := by
    rw [← g.count_total lt]
    apply sum_le_sum
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    rw [axis_mem] at mem
    exact Nat.le_of_lt_succ (none x (by omega) eq)
  rw [sum_const,smul_eq_mul,mul_assoc 3 J b,sample_size hi lt,v] at cap
  omega

private theorem loss (g : Good Z W (3*b+r) 3 b) (big : 3<b)
    (rmod : r%3=2) (small : r≤b-2) (hx : x<W) (v : 3≤count Z x 3) :
    2≤holes (missing Z W (3*b+r)) x := by
  have h := Phases.height g big.ne hx
  have cap : count Z x 3=3 := by
    by_contra bad
    have := Nat.mul_le_mul_left b (show 4≤count Z x 3 by omega)
    omega
  rw [cap] at h
  omega

private theorem loss_pair {x y : ℕ} (S : Finset (ℕ × ℕ)) (ne : x≠y) :
    holes S x + holes S y ≤ S.card := by
  unfold holes
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ S, 1 := by
      refine sum_le_sum fun z _ => ?_
      split_ifs <;> omega
    _ = S.card := by simp

/-- A horizontal tile through column b+1 also meets column b or 2b.
The open strip between the two columns is only b-1 cells wide. -/
private theorem crossing (Z : Fin n → Box) (hb : 3<b) :
    count Z (b+1) b ≤ count Z b b + count Z (2*b) b := by
  unfold count
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases w : (Z i).w=b
  · simp only [Box.xs,axis_mem,w,and_true]
    split_ifs <;> omega
  · simp [w]

/-- At the area bound, both thresholds of the construction are necessary. -/
theorem necessary (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (rmod : r%3=2) (small : r≤b-2)
    (p : RealPacks (3*J*b+1) (3*b+r) 3 b (J*(3*b+r)+1)) :
    2≤J ∧ 5≤r := by
  obtain ⟨Z,g⟩ := integer_boxes p
  have big : 3<b := by omega
  have bmod : b%3=1 := by omega
  have v := (orientation_counts g big bmod rmod small rfl).2
  obtain ⟨x,hx,mx,vx⟩ := crowded g v 1 (by decide) (by decide)
  obtain ⟨y,hy,my,vy⟩ := crowded g v 2 (by decide) (by decide)
  have r5 : 5≤r := by
    have a := loss g big rmod small hx vx
    have c := loss g big rmod small hy vy
    have l := loss_pair (missing Z (3*J*b+1) (3*b+r)) (show x≠y by omega)
    rw [g.waste (area_identity b J r)] at l
    omega
  refine ⟨?_,r5⟩
  by_contra! low
  have one : J=1 := by omega
  subst J
  have w : (3*1*b+1)%b=1 := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have h : (3*b+r)%b=r := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have loc := vacancy_support g big w h small (area_identity b 1 r)
  have full := fun {x : ℕ} (hx : x<3*1*b+1) (nz : x%b≠0) =>
    ordinary g big bmod rmod small loc hx nz
  have forced (u : ℕ) (hu : u<3*1*b+1) (cu : 3≤count Z u 3) :
      u=0 ∨ u=b ∨ u=2*b ∨ u=3*b := by
    have rem : u%b=0 := by
      by_contra ne
      have := (full hu ne).1
      omega
    have e := Nat.div_add_mod u b
    have lim : u/b<4 := by
      by_contra! bad
      have := Nat.mul_le_mul_left b bad
      omega
    have cases (q : ℕ) (hq : q<4) : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
    rcases cases _ lim with z|z|z|z <;> rw [z] at e <;> omega
  have fx := forced x hx vx
  have fy := forced y hy vy
  rw [show x=b by omega] at vx
  rw [show y=2*b by omega] at vy
  have middle := (full (x:=b+1) (by omega) (by
    rw [add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    decide)).2
  have left := line g big.ne b
  have right := line g big.ne (2*b)
  have lx := Nat.mul_le_mul_left b vx
  have ly := Nat.mul_le_mul_left b vy
  have meet := crossing Z big
  omega

/-- Trimming one column leaves a rectangle tiled by two strips. -/
theorem trimmed (side : b=3*d+1) (rmod : r%3=2) (J : ℕ) :
    Cert (3*J*b+1) (3*b+r) 3 b 2 ((J*(3*b+r))*(3*b)) := by
  have f : Fill 3 b (3*b+r) := ⟨(b+r)/3,2,by omega⟩
  have c := f.strip J
  rw [show J*(3*b)=3*J*b by ring,show 3*J*b*(3*b+r)=J*(3*b+r)*(3*b) by ring] at c
  exact c.enlarge (Nat.le_succ _) le_rfl

/-- The unrestricted optimum for the whole family, including J=1 and r=2.
This statement makes no restriction on real positions or rotations. -/
theorem unrestricted (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (rmod : r%3=2) (small : r≤b-2) (n : ℕ) :
    RealPacks (3*J*b+1) (3*b+r) 3 b n ↔
      n≤J*(3*b+r)+(if 2≤J ∧ 5≤r then 1 else 0) := by
  by_cases yes : 2≤J ∧ 5≤r
  · rw [if_pos yes]
    exact exact_count side yes.1 yes.2 rmod small n
  rw [if_neg yes,add_zero]
  constructor
  · intro p
    by_contra! high
    exact yes (necessary side hd hj rmod small (restrict p high))
  · exact restrict ((trimmed side rmod J).sound (by decide) (by omega))

theorem example22 (n : ℕ) : RealPacks 22 26 3 7 n ↔ n≤26 :=
  unrestricted (d:=2) (b:=7) (J:=1) (r:=5) rfl (by decide) (by decide)
    (by decide) (by decide) n

theorem example_short (n : ℕ) : RealPacks 43 23 3 7 n ↔ n≤46 :=
  unrestricted (d:=2) (b:=7) (J:=2) (r:=2) rfl (by decide) (by decide)
    (by decide) (by decide) n

#print axioms vacancy_table
#print axioms orientation_counts
#print axioms necessary
#print axioms trimmed
#print axioms unrestricted
#print axioms example22
#print axioms example_short

end PalletLoading.FiveBlockFamily
