import IcosahedralCover

/-! A full deficit propagates across every edge. A partial deficit must
therefore occur between any fully deficient vertex and any centre. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open PlaneSix.DiscreteCurvature.Triangulation
open Surface
open scoped Classical

variable {D : Type*} [Surface D]

lemma deficit_max (x : D) : deficit x ≤ 2 := by
  have h := deficit_sum x
  have g := flag_sum x
  omega

lemma some_partial (x : D) (conn : Connected r s x) (y z : D)
    (high : deficit y=2) (ctr : ¬Normal z) : ∃ b : D, deficit b=1 := by
  by_contra! none
  have rev (a : D) (e : deficit a=2) : deficit (s a)=2 := by
    have h := interior_def (rev_interior (full_def e))
    have g := deficit_max (s a)
    have w := none (s a)
    omega
  have inv (a : D) : deficit a=2 ↔ deficit x=2 := by
    induction conn a with
    | refl => rfl
    | tail _ e ih =>
      rcases e with rfl|rfl
      · rwa [deficit_step]
      · exact (Iff.intro (fun e => by
          have g := rev _ e
          rw [edge_involution] at g
          exact g)
          (rev _)).trans ih
  exact ctr (full_def ((inv z).mpr ((inv y).mp high))).1

variable [Fintype D]

omit [Surface D] in
lemma none_fixed {f : D → D} (zero : fixedCount f=0) (x : D) : f x ≠ x := by
  have h := Finset.card_eq_zero.mp zero
  intro e
  have : x ∈ univ.filter (fun y => f y=y) := mem_filter.mpr ⟨mem_univ _,e⟩
  rw [h] at this
  simp at this

omit [Surface D] in
lemma unique_fixed {f : D → D} (one : fixedCount f=1) {x y : D}
    (hx : f x=x) (hy : f y=y) : x=y := by
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp one
  have e (z : D) (hz : f z=z) : z=w := by
    have : z ∈ univ.filter (fun a => f a=a) := mem_filter.mpr ⟨mem_univ _,hz⟩
    rw [hw] at this
    exact mem_singleton.mp this
  exact (e _ hx).trans (e _ hy).symm

/-- A non-fixed vertex with full deficit contributes five darts in
addition to all the fixed darts. The partial deficit makes the bound strict. -/
lemma high_cost (x : D) (conn : Connected r s x)
    (ctr : fixedCount ((r : D → D)^[5]) < Fintype.card D) (y : D)
    (high : deficit y=2) (moves : r y≠y) :
    2*(fixedCount (r : D → D) + 5) < ∑ b : D, deficit b := by
  obtain ⟨z,hz⟩ := nonconstant_exists ctr
  obtain ⟨b,hb⟩ := some_partial x conn y z high hz
  let u : D → D := fun a => if deficit a=2 then r a else a
  let w : D → ℕ := fun a => if deficit a=2 then 1 else 0
  have power (a : D) (e : deficit a=2) (n : ℕ) : u^[n] a = r^[n] a := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply,iterate_succ_apply,show u a=r a from if_pos e]
      exact ih _ (by rwa [deficit_step])
  have per (a : D) : u^[5] a = a := by
    by_cases h : deficit a=2
    · rw [power a h]
      exact (full_def h).1
    · exact iterate_fixed (show u a=a from if_neg h) _
  have less : fixedCount u < Fintype.card D := by
    unfold fixedCount
    rw [←card_univ]
    apply card_lt_card
    exact ⟨filter_subset _ _,fun h => moves (by
      have m := (mem_filter.mp (h (mem_univ y))).2
      simpa [u,high] using m)⟩
  obtain ⟨m,hm⟩ := prime_fixed u (by decide : Nat.Prime 5) per
  have point (a : D) :
      (if u a=a then 1 else 0) + w a = 1 + (if r a=a then 1 else 0) := by
    by_cases h : deficit a=2
    · simp [u,w,h,add_comm]
    · have nr : r a≠a := fun e => h (fixed_high e).1
      simp [w,u,h,nr]
  have sum : fixedCount u + ∑ a, w a = Fintype.card D + fixedCount (r : D → D) := by
    have g := Fintype.sum_congr _ _ point
    rw [fix_sum,fix_sum]
    simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] using g
  have strict : ∑ a, 2 * w a < ∑ a : D, deficit a := by
    apply sum_lt_sum
    · intro a _
      dsimp only [w]
      split <;> omega
    · exact ⟨b,mem_univ b,by simp [w,hb]⟩
  rw [←mul_sum] at strict
  omega

theorem exclude48 (x : D) (conn : Connected r s x)
    (n : Fintype.card D=48) (a : fixedCount ((r : D → D)^[5])=36)
    (p : fixedCount (r : D → D)=1) (f : fixedCount (s : D → D)=0) : False := by
  obtain ⟨y,hy⟩ := fixed_exists (show 0 < fixedCount (r : D → D) by omega)
  have move : r (s y)≠s y := fun e => none_fixed f y (unique_fixed p e hy)
  have cost := high_cost x conn (by omega) (s y) (fixed_high hy).2 move
  have total := total_deficit (D:=D)
  omega

lemma low40 (x : D) (conn : Connected r s x)
    (n : Fintype.card D=40) (a : fixedCount ((r : D → D)^[5])=30)
    (p : fixedCount (r : D → D)=0) (y : D) : deficit y ≤ 1 := by
  have g := deficit_max y
  by_contra! h
  have cost := high_cost x conn (by omega) y (by omega) (none_fixed p y)
  have total := total_deficit (D:=D)
  omega

end PlaneSix.Darts
end

/-! Work on a forty-dart orbit itself. Only the link identities are used,
so repeated vertices or edges in a projected face cause no problem. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open PlaneSix.DiscreteCurvature.Triangulation
open Surface
open scoped Classical

variable {D : Type*} [Surface D]

def mark (x : D) := deficit x * special (r (r x))
def incidence (x : D) := centre x * deficit (s x)

lemma mark_split (low : ∀ d : D, deficit d ≤ 1) (x : D) :
    mark x=1 ↔ deficit x=1 ∧ special (r (r x))=1 := by
  have h := low x
  by_cases e : deficit x=0
  · simp [mark,e]
  · simp [mark,show deficit x=1 by omega]

lemma mark_characterization (low : ∀ d : D, deficit d ≤ 1) (x : D) :
    mark x=1 ↔ Interior x ∧ Interior (l x) := by
  rw [mark_split low]
  constructor
  · intro h
    obtain ⟨a,b⟩ := h
    have n : Normal x := normal_of_pos (by omega)
    have eq := ordinary_sum n
    have e : Interior x := ⟨n,by omega,by omega,by omega⟩
    exact ⟨e,left_interior e b⟩
  · rintro ⟨a,b⟩
    have eq := ordinary_sum a.1
    have pos := interior_def a
    have le := low x
    have h := b.2.1
    obtain ⟨_,i,j,k⟩ := a
    exact ⟨by omega,by omega⟩

variable [Fintype D]

lemma corner_counts (low : ∀ d : D, deficit d ≤ 1)
    (tot : ∑ d : D, deficit d=10) : (∑ d : D, mark d)=2 ∧ (∑ d : D, incidence d)=2 := by
  let w := fun (k : ℕ) (x : D) => deficit x * special (r^[k] x)
  have step (k : ℕ) : (∑ x, w (k+1) x)=∑ x, w k x := by
    rw [← shiftSum turn_bij (w k)]
    simp only [w,iterate_succ_apply,deficit_step]
  have cnt (x : D) : w 0 x + w 1 x + w 2 x + w 3 x + w 4 x = deficit x := by
    have eq := deficit_sum x
    unfold neighbours at eq
    by_cases z : deficit x=0
    · simp [w,z]
    have one : deficit x=1 := by have := low x; omega
    have h := (ordinal_facts (normal_of_pos (show 0<deficit x by omega))).1
    simp only [w,iterate_succ_apply,iterate_zero_apply,one,one_mul]
    omega
  have eq := Fintype.sum_congr _ _ cnt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    step 3,step 2,step 1,step 0,tot] at eq
  have u : (∑ d, w 0 d)=2 := by omega
  refine ⟨?_,?_⟩
  · change (∑ d, w 2 d)=2
    rw [step 1,step 0,u]
  · rw [←shiftSum cross_bij incidence]
    have id (x : D) : incidence (s x) = w 0 x := by
      unfold incidence
      rw [edge_involution,mul_comm]
      rfl
    simp only [id,u]

/-- With only two incidences, three positions in a centre's link cannot
all point to deficient neighbours. -/
lemma no_three (u : fixedCount ((r : D → D)^[2])=0)
    (cnt : (∑ d : D, incidence d)=2)
    (c : D) (h : centre c=1)
    (a : 0<deficit (s (l c))) (b : 0<deficit (s c)) (d : 0<deficit (s (r c))) : False := by
  have q : r (r c)≠c := none_fixed u c
  have nr : r c≠c := fun e => q (by rw [e,e])
  have nl : l c≠c := fun e => nr (by simpa only [rl] using (congrArg r e).symm)
  have f : l c≠r c := fun e => q (by rw [←e,rl])
  have g := sum_le_univ_sum_of_nonneg (s:=({l c,c,r c} : Finset D))
    (f:=incidence) (fun _ => Nat.zero_le _)
  rw [cnt,sum_insert (by simp [nl,f]),sum_insert (by simp [Ne.symm nr]),sum_singleton] at g
  simp only [incidence,centre_back,centre_step,h,one_mul] at g
  omega

lemma carry_mark (low : ∀ d : D, deficit d ≤ 1)
    (u : fixedCount ((r : D → D)^[2])=0) (cnt : (∑ d : D, incidence d)=2)
    (x : D) (hx : mark x=1) : mark (r (s x))=1 := by
  obtain ⟨i,j⟩ := (mark_characterization low x).mp hx
  have y := rev_interior i
  have z := rev_interior j
  rw [mark_characterization low,lr]
  have norm := (show SameVertex (s x) (r (s x)) from ⟨1,rfl⟩).normal y.1
  refine ⟨⟨norm,by rw [lr]; exact y.2.2.1,y.2.2.2,?_⟩,y⟩
  by_contra bad
  have bad' : special (r (r (s x))) = 1 := by
    unfold special at bad ⊢
    omega
  have other := flank_l (r (s x))
  rw [rev_next,bad'] at other
  have w := interior_def (rev_interior (left_interior y bad'))
  have v := interior_def (rev_interior (right_interior z other))
  rw [flank_value] at w
  rw [flank_value'] at v
  have h := ((mark_split low x).mp hx).2
  apply no_three u cnt (s (r (r x))) h
  · rw [flank_value,(ordinal_facts i.1).2.2.1]
    exact v
  · rw [edge_involution,deficit_step,deficit_step]
    exact interior_def i
  · rw [flank_value',lr]
    exact w

omit [Surface D] in
/-- An invariant pair under a permutation of order dividing three consists
of fixed points. Extend its restriction by the identity off the pair. -/
lemma pair_fixed (t : D → D) (w : D → ℕ) (ht : ∀ x, t^[3] x=x)
    (hw : ∀ x, w x ≤ 1) (pres : ∀ x, w x=1 → w (t x)=1)
    (size : (∑ x, w x)=2) : 2≤fixedCount t := by
  let v := fun x => if w x=1 then t x else x
  have per (x : D) : v^[3] x=x := by
    by_cases a : w x=1
    · change v (v (v x))=x
      have b := pres x a
      have c := pres _ b
      simp only [v,if_pos a,if_pos b,if_pos c]
      exact ht x
    · exact iterate_fixed (show v x=x from if_neg a) _
  obtain ⟨m,e⟩ := prime_fixed v (by decide : Nat.Prime 3) per
  have lb : Fintype.card D ≤ fixedCount v + (∑ x, w x) := by
    rw [fix_sum,←sum_add_distrib,show Fintype.card D=(∑ _ : D,(1:ℕ)) by simp]
    apply sum_le_sum
    intro x _
    by_cases a : w x=1
    · omega
    · rw [if_pos (show v x=x from if_neg a)]
      omega
  have all : fixedCount v=Fintype.card D := by omega
  have fix (x : D) : v x=x := by
    have e := eq_of_subset_of_card_le (filter_subset (fun a => v a=a) univ)
      (by rw [card_univ]; exact all.ge)
    have mem : x∈univ.filter (fun a => v a=a) := by rw [e]; exact mem_univ _
    exact (mem_filter.mp mem).2
  rw [←size,fix_sum]
  apply sum_le_sum
  intro x _
  have b := hw x
  by_cases a : w x=1
  · have eq := fix x
    rw [show v x=t x from if_pos a] at eq
    rw [if_pos eq]
    exact b
  · omega

theorem exclude40 (x : D) (conn : Connected r s x)
    (n : Fintype.card D=40) (a : fixedCount ((r : D → D)^[5])=30)
    (p : fixedCount (r : D → D)=0) (u : fixedCount ((r : D → D)^[2])=0)
    (g : fixedCount ((r ∘ s) : D → D)=1) : False := by
  have low := low40 x conn n a p
  have tot : (∑ d : D, deficit d)=10 := by
    have := total_deficit (D:=D)
    omega
  obtain ⟨size,cnt⟩ := corner_counts low tot
  have one (y : D) : mark y≤1 := by
    unfold mark special
    exact (Nat.mul_le_mul (low y) (Nat.sub_le 1 _)).trans (by decide)
  have := pair_fixed (r ∘ s) mark triangle one (carry_mark low u cnt) size
  omega

end PlaneSix.Darts
end
