import Darts
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Integral curvature from cycle counts, with short cycles allowed. -/
noncomputable section
namespace PlaneSix.Darts
open Function Equiv Equiv.Perm Finset
open scoped Classical

variable {D : Type*} [Fintype D]

def fixedCount (f : D → D) : ℕ := (univ.filter (fun x => f x = x)).card

lemma fix_sum (f : D → D) :
    fixedCount f = ∑ x : D, if f x=x then (1:ℕ) else 0 := by
  unfold fixedCount
  rw [card_filter]

private lemma primeCycles [DecidableEq D] (r : Perm D) {p : ℕ}
    (pr : Nat.Prime p) (h : r ^ p = 1) :
    ∃ k : ℕ, #r.support=p*k ∧ sign r = (-1 : ℤˣ)^((p+1)*k) := by
  have c : r.cycleType = Multiset.replicate r.cycleType.card p := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, ?_⟩
    intro m hm
    have e := (Nat.dvd_prime pr).mp
      (dvd_trans (dvd_of_mem_cycleType hm) (orderOf_dvd_of_pow_eq_one h))
    have le := two_le_of_mem_cycleType hm
    omega
  refine ⟨r.cycleType.card,?_,?_⟩
  · rw [←sum_cycleType r,c,Multiset.sum_replicate,smul_eq_mul,Multiset.card_replicate,mul_comm]
  · rw [sign_of_cycleType,c,Multiset.sum_replicate,smul_eq_mul,Multiset.card_replicate]
    congr 1
    ring

private lemma support_add [DecidableEq D] (r : Perm D) :
    #r.support + fixedCount r = Fintype.card D := by
  have f : fixedCount r = (r.supportᶜ).card := by
    unfold fixedCount
    apply congrArg Finset.card
    ext x
    simp [Equiv.Perm.mem_support]
  rw [f,card_compl]
  have t := card_le_univ r.support
  omega

lemma prime_fixed (r : D → D) {p : ℕ}
    (pr : Nat.Prime p) (hr : ∀ x, r^[p] x=x) :
    ∃ k : ℕ, Fintype.card D = p*k + fixedCount r := by
  let R := Equiv.ofBijective r (periodic_bijective pr.pos hr)
  have pow : R ^ p = 1 := by
    ext x
    rw [coe_pow]
    exact hr x
  obtain ⟨k,hk,_⟩ := primeCycles R pr pow
  exact ⟨k, by rw [← hk]; exact (support_add R).symm⟩

lemma fixed_on_fixed (r : D → D) {p : ℕ} (pr : Nat.Prime p) :
    ∃ k : ℕ, fixedCount (r^[p]) = p*k + fixedCount r := by
  let A := {x : D // r^[p] x = x}
  let u : A → A := fun a => ⟨r a.val,(iterate_succ_apply r p a.val).symm.trans
      ((iterate_succ_apply' r p a.val).trans (congrArg r a.property))⟩
  have pow (n : ℕ) (a : A) : (u^[n] a).val = r^[n] a.val := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact congrArg r ih
  have hu (a : A) : u^[p] a = a := Subtype.ext ((pow p a).trans a.property)
  obtain ⟨k,h⟩ := prime_fixed u pr hu
  have f : fixedCount u = fixedCount r := by
    unfold fixedCount
    let i : A → D := fun a => a.val
    have inj : Injective i := Subtype.val_injective
    have same : (univ.filter (fun a : A => u a=a)).image i =
        univ.filter (fun x : D => r x=x) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _,congrArg i (mem_filter.mp hy).2⟩
      · intro hx
        have e := (mem_filter.mp hx).2
        let a : A := ⟨x,iterate_fixed e p⟩
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,Subtype.ext e⟩,rfl⟩
    rw [←same,card_image_of_injective _ inj]
    apply congrArg Finset.card
    ext x
    simp
  refine ⟨k,?_⟩
  have ct : Fintype.card A = fixedCount (r^[p]) := by
    unfold A
    rw [Fintype.card_subtype]
    rfl
  rwa [ct,f] at h

lemma matched_parity (r s : D → D) (hr : ∀ x, r^[10] x=x)
    (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x) :
    ∃ v w j : ℕ, Fintype.card D = 2*v + fixedCount (r^[5]) ∧
      Fintype.card D = 2*w + fixedCount s ∧ v+w=2*j := by
  let R := Equiv.ofBijective r (periodic_bijective (by decide : 0<10) hr)
  let S := hs.toPerm
  have h1 : (R^5)^2 = 1 := by
    rw [←pow_mul]
    ext x
    rw [coe_pow]
    exact hr x
  have h2 : S^2 = 1 := by
    ext x
    rw [coe_pow]
    exact hs x
  have h3 : (R*S)^3 = 1 := by
    ext x
    rw [coe_pow]
    exact ht x
  obtain ⟨v,hv,ev⟩ := primeCycles (R^5) (by decide : Nat.Prime 2) h1
  obtain ⟨w,hw,ew⟩ := primeCycles S (by decide : Nat.Prime 2) h2
  have e : sign (R^5)*sign S=1 := by
    have e1 := congrArg sign h3
    rw [map_pow,map_mul,map_one] at e1
    rw [map_pow]
    have odd3 (x : ℤˣ) : x^3=x := by
      rcases Int.units_eq_one_or x with h|h <;> rw [h] <;> decide
    have odd5 (x : ℤˣ) : x^5=x := by
      rcases Int.units_eq_one_or x with h|h <;> rw [h] <;> decide
    rw [odd3] at e1
    rw [odd5]
    exact e1
  rw [ev,ew,←pow_add] at e
  have even := (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤˣ)≠1)).mp e
  obtain ⟨j,hj⟩ := even
  refine ⟨v,w,(v+w)/2,?_,?_,by omega⟩
  · have g := support_add (R^5)
    rw [hv,coe_pow] at g
    exact g.symm
  · have g := support_add S
    rw [hw] at g
    exact g.symm

omit [Fintype D] in
/-- Transport a periodicity statement along an orbit. -/
lemma is_period_on {f : D → D} {x y : D} {k : ℕ} (e : cl f x = cl f y)
    (h : f^[k] x = x) : f^[k] y = y := by
  have same : circle f x = circle f y := congrArg Subtype.val e
  have q : y ∈ circle f x := by rw [same]; exact ⟨0,rfl⟩
  obtain ⟨i,rfl⟩ := q
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, h]

lemma prime_bound (f : D → D) {k : ℕ} (pos : 0<k) (per : ∀ x, f^[k] x=x) :
    Fintype.card D + (k-1)*fixedCount f ≤ k * Fintype.card (Cycles f) := by
  have aux := fiber_count f k (fun x => 1 + (k-1) * (if f x=x then 1 else 0))
    (by
      intro c
      obtain ⟨x,hx⟩ := cl_onto f c
      refine ⟨x,hx,?_⟩
      by_cases a : f x=x
      · refine ⟨1,by decide,a,?_⟩
        intro y _
        dsimp only
        split <;> simp <;> omega
      · refine ⟨k,pos,per x,?_⟩
        intro y hy
        have ny : f y ≠ y := fun eq => a (is_period_on (k:=1) (hy.trans hx.symm) eq)
        simp [ny])
  rw [fix_sum]
  simpa only [sum_add_distrib, ← mul_sum, sum_const,card_univ,smul_eq_mul,mul_one] using aux

open PlaneSix.DiscreteCurvature.Triangulation
open Surface
variable [Surface D]

lemma turn_bound :
    Fintype.card D + fixedCount ((r : D → D)^[5]) +
       4*fixedCount (r : D → D) + 4*fixedCount ((r : D → D)^[2]) ≤
       10 * Fintype.card (Cycles (r : D → D)) := by
  let wt := fun y : D => 1 + (if r^[5] y=y then 1 else 0) +
    4*(if r y=y then 1 else 0) + 4*(if r^[2] y=y then 1 else 0)
  have aux := fiber_count r 10 wt (by
    intro c
    obtain ⟨x,hx⟩ := cl_onto r c
    refine ⟨x,hx,?_⟩
    have uniform (y : D) (hy : cl r y=c) : wt y = wt x := by
      have iff (k : ℕ) : r^[k] y=y ↔ r^[k] x=x :=
        ⟨is_period_on (hy.trans hx.symm),is_period_on (hx.trans hy.symm)⟩
      have one : r y=y ↔ r x=x := iff 1
      simp only [wt,iff 5,one,iff 2]
    by_cases a : r x=x
    · refine ⟨1,by decide,a,?_⟩
      intro y hy
      rw [uniform y hy]
      dsimp [wt]
      split_ifs <;> omega
    by_cases b : r^[2] x=x
    · refine ⟨2,by decide,b,?_⟩
      intro y hy
      have d : r^[5] x≠x := by
        intro bad
        apply a
        rw [show 5=1+2+2 by decide,iterate_add_apply,b,iterate_add_apply,b] at bad
        exact bad
      rw [uniform y hy]
      simp only [wt,if_neg d, if_neg a, if_pos b]
      decide
    by_cases d : r^[5] x=x
    · refine ⟨5,by decide,d,?_⟩
      intro y hy
      rw [uniform y hy]
      simp only [wt,if_neg a,if_neg b,if_pos d]
      decide
    · refine ⟨10,by decide,rotate_ten x,?_⟩
      intro y hy
      rw [uniform y hy]
      simp only [wt,if_neg a,if_neg b,if_neg d]
      decide)
  rw [fix_sum,fix_sum,fix_sum]
  simpa only [wt,sum_add_distrib,←mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] using aux

/-- Integral curvature with all short cycles counted, without an embedding assumption. -/
theorem integral_curvature (x : D) (conn : Connected r s x) :
   3*fixedCount ((r : D → D)^[5]) +
   12*(fixedCount (r : D → D)+fixedCount ((r : D → D)^[2])) +
   15*fixedCount (s : D → D) + 20*fixedCount ((r ∘ s) : D → D) = 2*Fintype.card D + 60 := by
  have e := euler conn rotate_ten edge_involution triangle
  have a := turn_bound (D:=D)
  have b := prime_bound (s : D → D) (by decide : 0<2) edge_involution
  have c := prime_bound ((r ∘ s) : D → D) (by decide : 0<3) triangle
  have d : 5 * Fintype.card D ≤ 7 * fixedCount ((r : D → D)^[5]) := by
    rw [fix_sum]
    simpa only [tip,Normal] using (normal_count (D:=D))
  obtain ⟨v,w,j,vv,ww,jj⟩ := matched_parity (r : D → D) s rotate_ten edge_involution triangle
  obtain ⟨q,hq⟩ := fixed_on_fixed (r : D → D) (by decide : Nat.Prime 2)
  obtain ⟨i,hi⟩ := fixed_on_fixed (r : D → D) (by decide : Nat.Prime 5)
  obtain ⟨l,hl⟩ := prime_fixed ((r ∘ s) : D → D) (by decide : Nat.Prime 3) triangle
  have rr (y : D) : (r^[2])^[5] y=y := by rw [←iterate_mul]; exact rotate_ten y
  obtain ⟨m,hm⟩ := prime_fixed ((r : D → D)^[2]) (by decide : Nat.Prime 5) rr
  have pos : 0<Fintype.card D := Fintype.card_pos_iff.mpr ⟨x⟩
  have ub : 3*fixedCount ((r : D → D)^[5]) +
      12*(fixedCount (r : D → D)+fixedCount ((r : D → D)^[2])) +
      15*fixedCount (s : D → D) + 20*fixedCount ((r ∘ s) : D → D) ≤ 2*Fintype.card D + 60 := by
    omega
  clear e a b c
  have lb : 2*Fintype.card D < 3*fixedCount ((r : D → D)^[5]) := by omega
  have eq : 3*fixedCount ((r : D → D)^[5]) +
      12*(fixedCount (r : D → D)+fixedCount ((r : D → D)^[2])) +
      15*fixedCount (s : D → D) + 20*fixedCount ((r ∘ s) : D → D) +
      60*(j+i+m+l) = 2*Fintype.card D + 60*Fintype.card D := by
    omega
  omega

end PlaneSix.Darts
end

/-! Counting the neighbours of an ordinary vertex which are centres.
The formulas count occurrences in the link even if the action has shorter cycles. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open PlaneSix.DiscreteCurvature.Triangulation
open Surface
open scoped Classical

variable {D : Type*} [Surface D] {x y : D}

def centre (x : D) := 1 - tip x
def neighbours (x : D) := special x + special (r x) + special (r (r x)) +
  special (r (r (r x))) + special (r (r (r (r x))))
def deficit (x : D) := 2*tip x - neighbours x

lemma flag_sum (x : D) : centre x + tip x = 1 := by
  unfold centre tip
  split <;> decide

lemma tip_step (x : D) : tip (r x) = tip x := by
  have h : SameVertex x (r x) := ⟨1,rfl⟩
  have e : Normal (r x) ↔ Normal x := ⟨h.symm.normal,h.normal⟩
  exact if_congr e rfl rfl

lemma normal_of_pos (h : 0<deficit x) : Normal x := by
  by_contra nn
  simp only [deficit,tip,if_neg nn] at h
  omega

lemma deficit_sum (x : D) : deficit x + neighbours x = 2*tip x :=
  Nat.sub_add_cancel (local_bound x)

lemma deficit_step (x : D) : deficit (r x) = deficit x := by
  unfold deficit
  rw [tip_step]
  by_cases n : Normal x
  · change r (r (r (r (r x))))=x at n
    unfold neighbours
    rw [n]
    omega
  · simp only [tip,if_neg n]
    omega

lemma deficit_back (x : D) : deficit (l x) = deficit x := by
  rw [← deficit_step (l x),rl]

lemma centre_step (x : D) : centre (r x)=centre x := by
  unfold centre
  rw [tip_step]

lemma centre_back (x : D) : centre (l x)=centre x := by
  rw [← centre_step (l x),rl]

lemma contact (x : D) : special (s x) = centre x := by
  unfold centre special
  rw [edge_involution]

lemma flank_l (x : D) : special (l (s x)) = special (r x) := by
  unfold special
  rw [third,tip_step]

lemma flank_r (x : D) : special (r (s x)) = special (l x) := by
  rw [← flank_l,edge_involution]

lemma rev_next (x : D) : s (r (s x)) = l (s (l x)) := by
  have h := third (l x)
  rw [rl] at h
  rw [←h,edge_involution]

lemma flank_value (x : D) : deficit (s (l (s x))) = deficit (s (r x)) := by
  rw [third,deficit_step]

lemma flank_value' (x : D) : deficit (s (r (s x))) = deficit (s (l x)) := by
  rw [rev_next,deficit_back]

lemma ordinal_facts (n : Normal x) :
    tip x = 1 ∧ centre x=0 ∧ r (r (r x))=l (l x) ∧ r (r (r (r x)))=l x := by
  have t : tip x=1 := if_pos n
  have b : r (r (r (r x)))=l x := by
    have e := congrArg l (show r (r (r (r (r x))))=x from n)
    rwa [lr] at e
  exact ⟨t, by rw [centre,t], by rw [←b,lr], b⟩

lemma ordinary_sum (n : Normal x) :
    deficit x + (special x + special (r x) + special (r (r x)) +
      special (l (l x)) + special (l x)) = 2 := by
  obtain ⟨t,_,e,f⟩ := ordinal_facts n
  have a := deficit_sum x
  unfold neighbours at a
  rw [f,e,t] at a
  exact a

/-- Both incident triangles consist of ordinary corners. -/
def Interior (x : D) := Normal x ∧ special (l x)=0 ∧ special x=0 ∧ special (r x)=0

lemma rev_interior (a : Interior x) : Interior (s x) := by
  obtain ⟨n,i,j,k⟩ := a
  refine ⟨?_,by rw [flank_l,k],by rw [contact,(ordinal_facts n).2.1],by rw [flank_r,i]⟩
  by_contra q
  simp [special,tip,q] at j

lemma interior_def (a : Interior x) : 0<deficit x := by
  obtain ⟨n,i,j,k⟩ := a
  have p := no_pair (r (r x))
  rw [(ordinal_facts n).2.2.1] at p
  have := ordinary_sum n
  omega

lemma full_def (a : deficit x=2) : Interior x := by
  have n : Normal x := normal_of_pos (by omega)
  have h := ordinary_sum n
  exact ⟨n,by omega,by omega,by omega⟩

lemma left_interior (a : Interior x) (h : special (r (r x))=1) : Interior (l x) := by
  have m : SameVertex x (l x) := ⟨9,rfl⟩
  have p := no_pair (r (r x))
  rw [(ordinal_facts a.1).2.2.1] at p
  exact ⟨m.normal a.1, by omega,a.2.1, by rw [rl,a.2.2.1]⟩

lemma right_interior (a : Interior x) (h : special (l (l x))=1) : Interior (r x) := by
  have m : SameVertex x (r x) := ⟨1,rfl⟩
  have p := no_pair (r (r x))
  rw [(ordinal_facts a.1).2.2.1] at p
  exact ⟨m.normal a.1, by rw [lr,a.2.2.1],a.2.2.2,by omega⟩

/-- A deficient vertex has two adjacent internal edges. -/
lemma two_internal (a : 0<deficit x) :
    ∃ y : D, Interior y ∧ Interior (l y) := by
  have n := normal_of_pos a
  have m : SameVertex x (l x) := ⟨9,rfl⟩
  have m' : SameVertex x (r x) := ⟨1,rfl⟩
  have b := ordinary_sum n
  by_cases e : special x=1
  · let y := l (l x)
    have ny : Normal y := (show SameVertex x y from ⟨9+9,iterate_add_apply ..⟩).normal n
    have gy : special (r (r y))=1 := by dsimp only [y]; rw [rl,rl,e]
    have t := ordinary_sum ny
    have p : 0<deficit y := by dsimp only [y]; rw [deficit_back,deficit_back]; exact a
    have q : Interior y := ⟨ny,by omega,by omega,by omega⟩
    exact ⟨y,q,left_interior q gy⟩
  by_cases f : special (r x)=1
  · have ny := m.normal n
    have p := ordinary_sum ny
    rw [rl,deficit_back] at p
    have q : Interior (l x) := ⟨ny,by omega,by omega,by rw [rl];omega⟩
    exact ⟨l x,q,left_interior q (by rw [rl,f])⟩
  by_cases g : special (l x)=1
  · have ny := (show SameVertex x (r (r x)) from ⟨2,rfl⟩).normal n
    have p := ordinary_sum ny
    simp only [deficit_step,lr] at p
    have t := (ordinal_facts n).2.2.2
    rw [t] at p
    have w : Interior (r (r x)) := ⟨ny,by rw [lr];omega,by omega,by omega⟩
    exact ⟨_,w,left_interior w (by rw [t,g])⟩
  have q : Interior x := ⟨n,by omega,by omega,by omega⟩
  by_cases h : special (r (r x))=1
  · exact ⟨_,q,left_interior q h⟩
  · have w : Interior (r x) := ⟨m'.normal n,by rw [lr];omega,by omega,by omega⟩
    exact ⟨_,w,by rw [lr];exact q⟩

lemma fixed_high (h : r x=x) : deficit x=2 ∧ deficit (s x)=2 := by
  have n : Normal x := iterate_fixed h 5
  have q := no_pair x
  rw [h] at q
  have first : deficit x=2 := by
    have a := deficit_sum x
    unfold neighbours at a
    simp only [h,(ordinal_facts n).1] at a
    omega
  have m := rev_interior (full_def first)
  have e : s (l (s x)) = r (s x) := by rw [third,h]
  have g := flank_l (r (s x))
  have u : s (r (s x)) = l (s x) := by rw [← e, edge_involution]
  rw [u] at g
  have b := no_pair (r (r (s x)))
  rw [(ordinal_facts m.1).2.2.1] at b
  have a := ordinary_sum m.1
  obtain ⟨_,u,v,w⟩ := m
  exact ⟨first,by omega⟩

variable [Fintype D]

lemma total_deficit :
    (∑ x : D, deficit x) + 5*Fintype.card D = 7*fixedCount ((r : D → D)^[5]) := by
  let R : D → D := r
  have bj := periodic_bijective (f:=R) (by decide : 0<10) rotate_ten
  have a : (∑ x : D, deficit x) + 5*(∑ x : D, special x) = 2*(∑ x : D,tip x) := by
    have g := Fintype.sum_congr _ _ (fun x => deficit_sum (x:D))
    unfold neighbours at g
    simp only [sum_add_distrib,←mul_sum] at g
    have cyc' (f : D → ℕ) := shiftSum (show Bijective (r : D → D) from bj) f
    rw [cyc' special,cyc' (fun x => special (r x)),cyc' special,
      cyc' (fun x => special (r (r x))),cyc' (fun x => special (r x)),cyc' special,
      cyc' (fun x => special (r (r (r x)))),cyc' (fun x => special (r (r x))),
      cyc' (fun x => special (r x)),cyc' special] at g
    omega
  have tt : (∑ x : D, special x) + (∑ x : D, tip x) = Fintype.card D := by
    rw [←shiftSum (edge_involution : Involutive (s : D → D)).bijective tip,←sum_add_distrib]
    have two (x : D) : special x + tip (s x) = 1 := flag_sum (s x)
    simp [two]
  have eq : fixedCount ((r : D → D)^[5]) = ∑ x : D, tip x := by
    rw [fix_sum]
    rfl
  omega

end PlaneSix.Darts
end
