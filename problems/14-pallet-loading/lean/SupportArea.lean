import SupportCell
import SupportSideClip
import SupportPositivePairs

/-! A uniform certificate bound in area units. The board area itself
suffices whenever both tile orientations fit. One extra unit covers
all smaller boards, including the case where neither orientation fits. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b k l m z w n N : ℕ}

/-- One positive cap test may need a larger ratio on a board too small
for a tile. The extra unit avoids this degeneracy. -/
def fieldLimit (W H a b : ℕ) : ℕ :=
  if max a b ≤ min W H then W*H else W*H+1

private theorem enough (W H a b : ℕ) : W*H ≤ fieldLimit W H a b := by
  unfold fieldLimit
  split <;> omega

private theorem positive_limit (ha : 0<a) (W H b : ℕ) : 0<fieldLimit W H a b := by
  unfold fieldLimit
  split
  · exact Nat.mul_pos (by omega) (by omega)
  · exact Nat.succ_pos _

private theorem first_cap (ha : 0<a) (order : a≤b)
    (h : Pass W H a b k l 1 (fieldLimit W H a b) 1) :
    k ≤ W/b*(H/a) := by
  unfold fieldLimit at h
  split at h
  · exact area_cap ha order (by omega) (by omega) h
  · exact positive_cap ha order
      (Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))) h

private theorem limits (ha : 0<a) (order : a≤b)
    (p : PositiveUnits W H a b k l (fieldLimit W H a b)) :
    k ≤ W/b*(H/a) ∧ l ≤ W/a*(H/b) := by
  have pos := positive_limit ha W H b
  have h := p 1 (fieldLimit W H a b) 1 (by decide) pos (by decide) pos le_rfl pos
  have v := p 1 1 (fieldLimit W H a b) (by decide) (by decide) pos pos pos le_rfl
  refine ⟨first_cap ha order h,?_⟩
  rw [mul_comm (W/a)]
  apply first_cap ha order
  rw [show fieldLimit H W a b=fieldLimit W H a b by
    unfold fieldLimit; rw [min_comm H W,mul_comm H W]]
  exact v.turn

/-- A single nonzero cost is controlled by its pure orientation cap. -/
private theorem single (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (cap : k≤W/b*(H/a)) (zero : l=0 ∨ w=0) : Pass W H a b k l m z w := by
  have x : W/b*z ≤ wall W a b m z := by
    have h : FitsInto W a b (wall W a b m z) m z := (wall_le_iff ha hb).mp le_rfl
    simpa using h 0 (W/b) (by simpa using Nat.div_mul_le_self W b)
  have y : H/a*m ≤ wall H a b m w := by
    have h : FitsInto H a b (wall H a b m w) m w := (wall_le_iff ha hb).mp le_rfl
    simpa using h (H/a) 0 (by simpa using Nat.div_mul_le_self H a)
  have empty : l*(m*w)=0 := by rcases zero with e|e <;> simp [e]
  apply enlarge hm x y
  simp only [empty,bar,Nat.mul_mod_left,mul_zero,min_eq_left (Nat.zero_le _),add_zero]
  exact (Nat.mul_le_mul_right _ cap).trans (le_of_eq (by ring))

private theorem bounded_units (ha : 0<a) (hb : 0<b) (size : W*H≤N)
    (first : k≤W/b*(H/a)) (second : l≤W/a*(H/b))
    (p : PositiveUnits W H a b k l N) : UnitTests W H a b k l := by
  intro m z w hm
  have vertical : ∀ Z V M, 0<M → (k=0 ∨ Z=0) → Pass W H a b k l M Z V := by
    intro Z V M pos zero
    rw [mul_comm (W/a)] at second
    exact (single (z:=V) ha hb pos second zero).turn
  rcases le_or_gt b W with wide|narrow
  · rcases le_or_gt b H with tall|short
    · apply clip_side ha hb hm first second
      by_contra bad
      obtain ⟨Z,V,M,pos,bound,sz,sv,fail⟩ := Vertex.reduce ha hb wide tall hm
        (min_le_right _ _) (min_le_right _ _) bad
      rcases Nat.eq_zero_or_pos Z with eq|hz
      · exact fail (vertical Z V M pos (Or.inr eq))
      rcases Nat.eq_zero_or_pos V with eq|hv
      · exact fail (single ha hb pos first (Or.inr eq))
      have small : b*M≤N := by
        calc
          _ ≤ b*(W/b*(H/b)) := Nat.mul_le_mul_left _ bound
          _ = (W/b*b)*(H/b) := by ring
          _ ≤ W*H := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_le_self _ _)
          _ ≤ N := size
      exact fail (p M Z V pos hz hv ((Nat.le_mul_of_pos_left _ hb).trans small)
        (sz.trans small) (sv.trans small))
    · rw [Nat.div_eq_of_lt short,mul_zero] at second
      exact single ha hb hm first (Or.inl (by omega))
  · rw [Nat.div_eq_of_lt narrow,zero_mul] at first
    exact vertical z w m hm (Or.inl (by omega))

/-- Positive ratios with all fields bounded by area, or area plus one
on the smaller boards, suffice for arbitrary natural counts. -/
theorem area_units_iff (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ PositiveUnits W H a b k l (fieldLimit W H a b) ∧
      PositiveUnits W H b a l k (fieldLimit W H a b) := by
  rw [units_iff ha hb]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun m z w hm _ _ _ _ _ => p m z w hm,
      fun m z w hm _ _ _ _ _ => q m z w hm⟩
  rintro ⟨p,q⟩
  have caps : k≤W/b*(H/a) ∧ l≤W/a*(H/b) := by
    rcases le_total a b with ab|ba
    · exact limits ha ab p
    · rw [show fieldLimit W H a b=fieldLimit W H b a by
        unfold fieldLimit; rw [max_comm a b]] at q
      exact (limits hb ba q).symm
  exact ⟨bounded_units ha hb (enough W H a b) caps.1 caps.2 p,
    bounded_units hb ha (enough W H a b) caps.2 caps.1 q⟩

private theorem flip_wall {u v : ℕ} (ha : 0<a) (hb : 0<b) :
    wall W a b u v = wall W b a v u :=
  le_antisymm ((wall_le_iff ha hb).mpr (exchange ((wall_le_iff hb ha).mp le_rfl)))
    ((wall_le_iff hb ha).mpr (exchange ((wall_le_iff ha hb).mp le_rfl)))

/-- The full simultaneous comparison is equivalent to this bounded
family of probes. No sum constraint on the orientation counts is needed. -/
theorem area_iff (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ ∀ p : Probe, p.Positive → p.Normal →
      p.Short (fieldLimit W H a b) → p.Admits W H a b k l := by
  constructor
  · exact fun h p hp unit _ => (compatible_iff ha hb).mp h p (Probe.valid_of_normal hp unit)
  intro tests
  apply (area_units_iff ha hb).mpr
  constructor
  · intro m z w hm hz hw sm sz sw
    exact tests ⟨m,z,m,w,m⟩ ⟨hm,hz,hm,hw,hm⟩ (Or.inl ⟨rfl,rfl⟩) ⟨sm,sz,sm,sw,sm⟩
  · intro m z w hm hz hw sm sz sw
    have h := tests ⟨z,m,w,m,m⟩ ⟨hz,hm,hw,hm,hm⟩ (Or.inr ⟨rfl,rfl⟩) ⟨sz,sm,sw,sm,sm⟩
    change k*(m*w)+l*(z*m)+bar (wall W a b z m) (wall H a b w m) m ≤
      wall W a b z m * wall H a b w m at h
    rw [flip_wall ha hb,flip_wall (W:=H) ha hb,add_comm (k*(m*w))] at h
    exact h

/-- An empty intersection is witnessed by two positive normalized
probes with all fields at most the indicated limit. -/
theorem area_pair_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.Positive ∧ q.Positive ∧ p.Normal ∧ q.Normal ∧
      p.Short (fieldLimit W H a b) ∧ q.Short (fieldLimit W H a b) ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l := by
  constructor
  · rintro ⟨p,q,_,_,_,_,_,_,yes⟩
    exact (verify_iff ha hb).mp ⟨p,q,yes⟩
  intro none
  by_contra absent
  let I (p : Probe) := p.span W H a b n
  let ok (p : Probe) := p.Positive ∧ p.Normal ∧ p.Short (fieldLimit W H a b)
  have one := positive_limit ha W H b
  have base : ∃ p, ok p :=
    ⟨⟨1,1,1,1,1⟩,by decide,by decide,one,one,one,one,one⟩
  have ub (p : Probe) (_ : ok p) : (I p).2≤n := by
    dsimp only [I,Probe.span]
    unfold interval
    split_ifs <;> omega
  have pairs (p q : Probe) (hp : ok p) (hq : ok q) : (I p).1 ≤ (I q).2 := by
    apply le_of_not_gt
    intro bad
    apply absent
    refine ⟨p,q,hp.1,hq.1,hp.2.1,hq.2.1,hp.2.2,hq.2.2,?_⟩
    simp only [verify,decide_eq_true_eq]
    refine ⟨ha,hb,Probe.valid_of_normal hp.1 hp.2.1,Probe.valid_of_normal hq.1 hq.2.1,?_⟩
    change min (I p).2 (I q).2 < max (I p).1 (I q).1
    omega
  obtain ⟨k,hk,h⟩ := pairwise ok I base ub pairs
  exact none ⟨k,n-k,by omega,(area_iff ha hb).mpr
    (fun p hp hunit sp => (p.span_iff.mp (h p ⟨hp,hunit,sp⟩)).2)⟩

/-- For every board this bound uses only the area, independently of
the tile lengths and the request. -/
theorem area_bits_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.Positive ∧ q.Positive ∧ p.Normal ∧ q.Normal ∧
      p.FitsBits ((W*H+1).log2+1) ∧ q.FitsBits ((W*H+1).log2+1) ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l := by
  constructor
  · rintro ⟨p,q,_,_,_,_,_,_,yes⟩
    exact (verify_iff ha hb).mp ⟨p,q,yes⟩
  intro h
  obtain ⟨p,q,hp,hq,np,nq,sp,sq,yes⟩ := (area_pair_iff ha hb).mpr h
  have small : fieldLimit W H a b ≤ W*H+1 := by unfold fieldLimit; split <;> omega
  have pos : 0<W*H+1 := Nat.succ_pos _
  have bound : W*H+1<2^((W*H+1).log2+1) := (Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _)
  have fits (r : Probe) (s : r.Short (fieldLimit W H a b)) : r.FitsBits ((W*H+1).log2+1) := by
    unfold Probe.Short at s
    unfold Probe.FitsBits
    omega
  exact ⟨p,q,hp,hq,np,nq,fits p sp,fits q sq,yes⟩

#print axioms area_units_iff
#print axioms area_iff
#print axioms area_pair_iff
#print axioms area_bits_iff
end PalletLoading.Support
