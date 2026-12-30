import FrameRegions
import Samples

/-! Consequences of a real packing in a child rectangle. We record the
loss as a natural number, using an equality of areas. The induction
invariant bans an area-tight member of the family at the current node. -/

namespace PalletLoading.Cuts
open Finset Lines Samples

structure Side (b : ℕ) : Prop where
  big : 7≤b
  residue : b%3=1

/-- J=0 is included. A board of width one accommodates no tile. -/
def Excluded (b U V D : ℕ) : Prop :=
  ∀ J : ℕ, U=3*J*b+1 → V=3*b+D → D%3=2 → D≤b-2 → False

structure Closed (b U V n D : ℕ) : Prop where
  pack : RealPacks U V 3 b n
  area : U*V=n*(3*b)+D
  excluded : Excluded b U V D

/-- Conditions on a child of width one modulo b. In the four alternatives
the displayed number of full periods is the quotient of V by b. -/
structure One (b U V D : ℕ) : Prop where
  levels : V=D ∨ V=b+D ∨ V=2*b+D ∨ V=3*b+D
  wide : b≤V → 1<U
  middle : (V=b+D ∨ V=2*b+D) → U%3≠1
  first : V=b+D → V%3=1
  low : V=D → 1<U → V%3=0
  high : V=3*b+D → V%3≠2

/-- Facts needed in the cut argument. -/
structure Child (b U V D : ℕ) : Prop where
  multiple : U%b=0 → D=0
  perfect : D=0 → U%3=0 ∨ V%3=0
  period : D=0 → U%b=0 ∨ V=b ∨ V=2*b ∨ V=3*b
  thin : V<b → U%b≤D
  short : V<b → D=0 → V%3=0
  one : U%b=1 → One b U V D

structure Edge (b U V D : ℕ) : Prop extends Child b U V D where
  border : D=0 ∨ U%b=1

variable {b U V n D : ℕ}

theorem Side.pos (s : Side b) : 0<b := (show 0<7 by decide).trans_le s.big
theorem Side.ne (s : Side b) : 3≠b := ne_of_lt ((show 3<7 by decide).trans_le s.big)

theorem no_tile (s : Side b) (p : RealPacks U V 3 b n) (small : U<3) : n=0 := by
  by_contra! bad
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨w,h,x,y,d,f,_⟩ := real_iff_nat.mp p
  have := s.big
  have := d i
  have := (f i).1
  omega

theorem residue_b (area : U*V=n*(3*b)+D) : (U%b*(V%b))%b=D%b := by
  rw [← Nat.mul_mod,area,← mul_assoc n,add_comm,Nat.add_mul_mod_self_right]

private theorem residue_three (area : U*V=n*(3*b)+D) : (U%3*(V%3))%3=D%3 := by
  rw [← Nat.mul_mod,area,show n*(3*b)+D=3*(n*b)+D by ring]
  omega

theorem bar_cost (s : Side b) (p : RealPacks U V 3 b n) (area : U*V=n*(3*b)+D) :
    bar U V b≤D := bar_lower p area (Or.inr rfl) s.pos

/-- In a short rectangle only horizontal tiles fit. Sampling the least
frequent column residue bounds the losses from both directions. -/
theorem thin_cost (s : Side b) (p : RealPacks U V 3 b n)
    (area : U*V=n*(3*b)+D) (short : V<b) :
    U%b*V≤D ∧ U*(V%3)≤D := by
  obtain ⟨Z,g⟩ := integer_boxes p
  have none : total Z 3=0 := by
    unfold total
    refine sum_eq_zero fun i _ => if_neg ?_
    intro e
    have h := card_le_card (g.yL i)
    simp only [Box.ys,axis_card] at h
    have := g.dir i
    have := s.ne
    omega
  have all := g.tile_total s.ne
  rw [none,add_zero] at all
  have q := Nat.mod_lt U s.pos
  have sz : (res b (U%b) (axis 0 U)).card=U/b := by
    have h := residue_count q U
    rw [if_neg (by omega : ¬U%b<U%b)] at h
    omega
  have cap : n≤U/b*(V/3) := by
    rw [← all,← g.count_total q]
    calc
      _ ≤ ∑ _ ∈ res b (U%b) (axis 0 U), V/3 := by
        refine sum_le_sum fun x _ => ?_
        have := line g s.ne x
        omega
      _ = _ := by rw [sum_const,smul_eq_mul,sz]
  have bound : n*(3*b)≤(U/b*b)*(V/3*3) :=
    (Nat.mul_le_mul_right (3*b) cap).trans_eq (by ring)
  constructor
  · have a := bound.trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self V 3))
    have e : (U/b*b)*V+U%b*V=U*V := by
      rw [← add_mul,mul_comm (U/b),Nat.div_add_mod]
    omega
  · have a := bound.trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self U b))
    have e : U*(V/3*3)+U*(V%3)=U*V := by
      rw [← mul_add,mul_comm (V/3),Nat.div_add_mod]
    omega

private theorem full_column (s : Side b) (p : RealPacks U V 3 b n)
    (area : U*V=n*(3*b)+D) (few : D<U) :
    ∃ i j : ℕ, V=3*i+b*j := by
  obtain ⟨Z,g⟩ := integer_boxes p
  obtain ⟨x,hx,free⟩ := avoid (missing Z U V) Prod.fst ((g.waste area).trans_lt few)
  have eq := g.full (x:=x) (axis_mem.mpr (by omega))
    (fun y _ hy => free (x,y) hy (Nat.mod_eq_of_lt hx))
  rw [g.by_width s.ne] at eq
  exact ⟨_,_,eq.symm⟩

private theorem low_fill (s : Side b) (p : RealPacks U V 3 b n)
    (area : U*V=n*(3*b)+D) (few : D<U) :
    (V<b → V%3=0) ∧ (V<2*b → V%3≠2) := by
  obtain ⟨i,j,e⟩ := full_column s p area few
  have m := s.residue
  constructor
  · intro h
    have t : j=0 := by
      by_contra! ne
      have := Nat.le_mul_of_pos_right b (show 0<j by omega)
      omega
    rw [t,mul_zero] at e
    omega
  · intro h
    have t : j≤1 := by
      by_contra! ne
      have := Nat.mul_le_mul_left b (show 2≤j by omega)
      omega
    rcases (show j=0 ∨ j=1 by omega) with z|z <;> rw [z] at e <;> omega

private theorem levels (s : Side b) (top : V<4*b) (m : V%b=D) :
    V=D ∨ V=b+D ∨ V=2*b+D ∨ V=3*b+D := by
  have q := (Nat.div_lt_iff_lt_mul s.pos).mpr top
  have e := Nat.div_add_mod V b
  have options (i : ℕ) (hi : i<4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases options _ q with h|h|h|h <;> rw [h] at e <;> omega

private theorem width_form (s : Side b) (w : U%b=1) (third : U%3=1) :
    ∃ J, U=3*J*b+1 := by
  have e : U=b*(U/b)+1 := by rw [← w,Nat.div_add_mod]
  have h : U%3=(b*(U/b)+1)%3 := congrArg (·%3) e
  have m := s.residue
  rw [Nat.add_mod,Nat.mul_mod,m,one_mul] at h
  have div : 3∣U/b := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨J,eq⟩ := div
  rw [eq] at e
  exact ⟨J,by rw [e,mul_comm b]⟩

private theorem one_child (s : Side b) (z : Closed b U V n D)
    (top : V<4*b) (small : D≤b-2) (w : U%b=1) : One b U V D := by
  have big := s.big
  have mb := s.residue
  have hm := residue_b z.area
  rw [w,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt (show D<b by omega)] at hm
  have third := residue_three z.area
  have few (wide : 1<U) : D<U := by
    by_cases h : U<b
    · rw [Nat.mod_eq_of_lt h] at w
      omega
    · omega
  have wide : b≤V → 1<U := by
    intro h
    by_contra! no
    have r := z.area
    rw [no_tile s z.pack (by omega),zero_mul,zero_add] at r
    have : U=1 := by rwa [Nat.mod_eq_of_lt (show U<b by omega)] at w
    rw [this,one_mul] at r
    omega
  refine ⟨levels s top hm,wide,?_,?_,?_,?_⟩
  · intro h eq
    rw [eq,one_mul,Nat.mod_mod] at third
    omega
  · intro h
    have a := (low_fill s z.pack z.area (few (wide (by omega)))).2 (by omega)
    by_contra bad
    rw [show V%3=0 by omega,mul_zero] at third
    omega
  · intro h q
    exact (low_fill s z.pack z.area (few q)).1 (by omega)
  · intro h hv
    rw [hv] at third
    obtain ⟨J,eq⟩ := width_form s w (show U%3=1 by omega)
    exact z.excluded J eq h (by omega) small

/-- All recurrences enter through Closed.excluded in the last height case. -/
theorem Closed.facts (z : Closed b U V n D) (s : Side b)
    (w : 0<U) (h : 0<V) (top : V<4*b) (small : D≤b-2) : Child b U V D := by
  have big := s.big
  have a := residue_b z.area
  have t := residue_three z.area
  have k := bar_cost s z.pack z.area
  have u := Nat.mod_lt U s.pos
  have v := Nat.mod_lt V s.pos
  refine ⟨?_,?_,?_,?_,?_,one_child s z top small⟩
  · intro eq
    rw [eq,zero_mul,Nat.zero_mod,Nat.mod_eq_of_lt (show D<b by omega)] at a
    omega
  · intro eq
    rw [eq] at t
    rcases (show U%3=0 ∨ U%3=1 ∨ U%3=2 by omega) with m|m|m <;>
      rw [m] at t <;> omega
  · intro eq
    rw [eq,bar,min_le_iff] at k
    have y : U%b=0 ∨ V%b=0 := by
      rcases k with low|low
      · exact Nat.mul_eq_zero.mp (by omega)
      · have := Nat.mul_pos (show 0<b-U%b by omega) (show 0<b-V%b by omega)
        omega
    rcases y with l|l
    · exact Or.inl l
    · have := levels s top l
      omega
  · intro short
    exact (Nat.le_mul_of_pos_right _ h).trans (thin_cost s z.pack z.area short).1
  · intro short eq
    exact (low_fill s z.pack z.area (by omega)).1 short

#print axioms thin_cost
#print axioms Closed.facts
end PalletLoading.Cuts
