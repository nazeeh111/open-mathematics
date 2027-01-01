import OrbitCounts
import Sheets

/-! Summing integer quantities over a finite fibre. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open scoped Classical

variable {D B : Type*} [Fintype D]

def mass (p : D → B) (w : D → ℕ) (i : B) : ℕ :=
  ∑ x : D, if p x=i then w x else 0

lemma mass_le {p : D → B} {f g : D → ℕ} (le : ∀ x, f x ≤ g x) (i : B) :
    mass p f i ≤ mass p g i := by
  unfold mass
  exact sum_le_sum fun x _ => by split <;> [exact le x; exact le_rfl]

lemma mass_add (p : D → B) (f g : D → ℕ) (i : B) :
    mass p (fun x => f x + g x) i = mass p f i + mass p g i := by
  unfold mass
  rw [←sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

lemma mass_total [Fintype B] (p : D → B) (w : D → ℕ) :
    (∑ i, mass p w i) = ∑ x, w x := by
  unfold mass
  rw [sum_comm]
  simp

lemma mass_scale (p : D → B) (w : D → ℕ) (c : ℕ) (i : B) :
    mass p (fun x => c*w x) i = c*mass p w i := by
  unfold mass
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by split <;> simp

lemma mass_pos (p : D → B) (w : D → ℕ) (x : D) :
    w x ≤ mass p w (p x) := by
  have a := Finset.single_le_sum
    (f:=fun y => if p y=p x then w y else 0) (s:=univ)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  simpa only [if_true,mass] using a

lemma carry {p : D → B} {u : D → D} {v : B → B} (hu : Bijective u) (hv : Injective v)
    (cov : ∀ x, p (u x)=v (p x)) (w : D → ℕ) (i : B) :
    mass p w (v i) = mass p (fun x => w (u x)) i := by
  unfold mass
  rw [←shiftSum hu (fun z => if p z=v i then w z else 0)]
  simp only [cov,hv.eq_iff]

lemma fibre_constant [Fintype B] (u v : D → D) (r s : B → B)
    (p : D → B) (hu : Bijective u) (hv : Bijective v)
    (hr : Injective r) (hs : Injective s)
    (ru : ∀ z, p (u z) = r (p z)) (sv : ∀ z, p (v z) = s (p z))
    (b : B) (conn : Connected r s b) :
    ∃ k : ℕ, Fintype.card D = Fintype.card B*k ∧
        ∀ i, mass p (fun _ => 1) i=k := by
  have fixed (i : B) : mass p (fun _ => 1) i = mass p (fun _ => 1) b := by
    induction conn i with
    | refl => rfl
    | tail _ e ih =>
      rcases e with rfl|rfl
      · exact (carry hu hr ru (fun _ => 1) _).trans ih
      · exact (carry hv hs sv (fun _ => 1) _).trans ih
  refine ⟨_,?_,fixed⟩
  have total := mass_total p (fun _ => 1)
  simpa [fixed] using total.symm

lemma fixed_projection [Fintype B] (p : D → B) (u : D → D) (r : B → B)
    (iff : ∀ x, u x=x ↔ r (p x)=p x) {k : ℕ}
    (same : ∀ i, mass p (fun _ => 1) i=k) :
    fixedCount u = fixedCount r * k := by
  have each (i : B) :
      mass p (fun x => if u x=x then 1 else 0) i = (if r i=i then 1 else 0)*k := by
    rw [←same i]
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases e : p x=i
    · simp [iff,e]
    · simp [e]
  rw [fix_sum,fix_sum,←mass_total p,sum_mul]
  exact sum_congr rfl fun i _ => each i

lemma no_fixed_count {f : D → D} (h : ∀ x, f x≠x) : fixedCount f=0 := by
  rw [fix_sum]
  simp only [if_neg (h _),sum_const_zero]

lemma fixed_exists {f : D → D} (h : 0<fixedCount f) : ∃ x, f x=x := by
  by_contra! e
  have := no_fixed_count e
  omega

lemma nonconstant_exists {f : D → D} (h : fixedCount f < Fintype.card D) : ∃ x, f x≠x := by
  by_contra! e
  rw [fix_sum] at h
  simp [e] at h

omit [Fintype D] in
lemma propagate {p : D → B} {u : D → D} {v : B → B}
    (cov : ∀ x, p (u x)=v (p x)) (k : ℕ) (x : D) :
    p (u^[k] x)=v^[k] (p x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',cov,ih]

end PlaneSix.Darts
end

/-! The three corners of a base triangle have fifteen distinct directed edges. -/
namespace PlaneSix.Darts
open Function Finset

def fanI (i : I) : Finset I :=
  {i,rotI i,rotI (rotI i),rotI (rotI (rotI i)),rotI (rotI (rotI (rotI i)))}

def patchI (i : I) := fanI i ∪ fanI (revI i) ∪ fanI (revI (rotI^[4] i))

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

lemma patch_card : ∀ i, (patchI i).card=15 := by
  decide +kernel

lemma fan_const (w : I → ℕ) (turn : ∀ i, w (rotI i)=w i) (i j : I) (h : j∈fanI i) :
    w j=w i := by
  simp only [fanI,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [turn]

lemma patch_min (w : I → ℕ) (turn : ∀ i, w (rotI i)=w i) (i : I)
    (a : 2≤w i) (b : 2≤w (revI i)) (c : 2≤w (revI (rotI^[4] i))) :
    30≤∑ j, w j := by
  have h : (∑ j ∈ patchI i, 2) ≤ ∑ j ∈ patchI i, w j := by
    apply sum_le_sum
    intro j e
    simp only [patchI,mem_union] at e
    rcases e with (e | e) | e
    · rwa [fan_const w turn _ _ e]
    · rwa [fan_const w turn _ _ e]
    · rwa [fan_const w turn _ _ e]
  rw [sum_const,patch_card,smul_eq_mul] at h
  exact h.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

end PlaneSix.Darts

/-! Push the two link counts down to the directed edges of an icosahedron. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open PlaneSix.DiscreteCurvature.Triangulation
open Surface
open scoped Classical

lemma rot_bij : Bijective rotI := periodic_bijective (by decide : 0<5) (fun i => (ico i).1)
lemma rev_bij : Bijective revI := (show Involutive revI from fun i => (ico i).2.1).bijective

class Over (D : Type*) [Surface D] where
  projI : D → I
  turnI : ∀ x, projI (r x) = rotI (projI x)
  acrossI : ∀ x, projI (s x) = revI (projI x)

open Over
variable {D : Type*} [Surface D] [Fintype D] [Over D]

omit [Over D] [Fintype D] in
lemma turn_bij : Bijective (r : D → D) := periodic_bijective (by decide : 0<10) rotate_ten

omit [Over D] [Fintype D] in
lemma cross_bij : Bijective (s : D → D) := (show Involutive (s : D → D) from edge_involution).bijective

omit [Fintype D] in
lemma five_step (x : D) : projI (r^[5] x) = projI x :=
  (propagate turnI 5 x).trans (ico _).1

def cap (D : Type*) [Surface D] [Fintype D] [Over D] : I → ℕ :=
  mass (projI : D → I) centre
def gap (D : Type*) [Surface D] [Fintype D] [Over D] : I → ℕ :=
  mass (projI : D → I) deficit

lemma pass_turn (w : D → ℕ) (i : I) :
    mass projI w (rotI i) = mass projI (fun x => w (r x)) i :=
  carry turn_bij rot_bij.injective turnI w i

lemma cap_step (i : I) : cap D (rotI i) = cap D i := by
  unfold cap
  rw [pass_turn]
  simp only [centre_step]

lemma gap_step (i : I) : gap D (rotI i) = gap D i := by
  unfold gap
  rw [pass_turn]
  simp only [deficit_step]

lemma cap_opposite (i : I) : cap D (revI i) = mass (projI : D → I) special i :=
  carry cross_bij rev_bij.injective acrossI centre i

/-- The half turn pairs precisely the centred lifts within each fibre. -/
lemma cap_even (i : I) : ∃ m, cap D i = 2*m := by
  let u : D → D := fun x => if projI x=i then r^[5] x else x
  have inv (x : D) : u^[2] x=x := by
    change u (u x)=x
    by_cases e : projI x=i
    · simp only [u,if_pos e,five_step]
      rw [←iterate_add_apply]
      exact rotate_ten x
    · simp only [u,if_neg e]
  have local_eq (x : D) :
      (if u x=x then 1 else 0) +
      (@ite ℕ (projI x=i) (Classical.propDecidable _) (centre x) 0) = 1 := by
    by_cases e : projI x=i
    · simp only [u,if_pos e]
      change tip x + centre x = 1
      rw [add_comm,flag_sum]
    · simp [u,e]
  have total : fixedCount u + cap D i = Fintype.card D := by
    unfold cap mass
    rw [fix_sum,←sum_add_distrib]
    calc
      _ = ∑ _ : D, (1:ℕ) := Fintype.sum_congr _ _ local_eq
      _ = Fintype.card D := by simp
  obtain ⟨m,hm⟩ := prime_fixed u (by decide : Nat.Prime 2) inv
  exact ⟨m,by omega⟩

lemma face_bound (i : I) : cap D i + cap D (revI i) + cap D (revI (rotI i)) ≤
    mass (projI : D → I) (fun _ => 1) i := by
  rw [cap_opposite,cap_opposite,pass_turn]
  unfold cap
  rw [←mass_add,←mass_add]
  apply mass_le
  intro x
  have a := no_pair x
  have b := flag_sum x
  have c := deficit_sum x
  unfold neighbours at c
  omega

lemma special_shift (i : I) (n : ℕ) :
    mass (projI : D → I) (fun x => special (r^[n] x)) i = cap D (revI (rotI^[n] i)) := by
  induction n generalizing i with
  | zero => exact (cap_opposite _).symm
  | succ n ih =>
    rw [iterate_succ_apply,←ih,pass_turn]
    rfl

lemma gap_even (i : I) : ∃ m, gap D i = 2*m := by
  have e : gap D i + mass (projI : D → I) neighbours i =
      2*mass (projI : D → I) tip i := by
    unfold gap
    rw [←mass_add,←mass_scale]
    simp only [deficit_sum]
  unfold neighbours at e
  simp only [mass_add] at e
  have eq (n : ℕ) : ∃ m, mass (projI : D → I) (fun x => special (r^[n] x)) i = 2*m := by
    rw [special_shift]
    exact cap_even _
  obtain ⟨m0,e0⟩ := eq 0
  obtain ⟨m1,e1⟩ := eq 1
  obtain ⟨m2,e2⟩ := eq 2
  obtain ⟨m3,e3⟩ := eq 3
  obtain ⟨m4,e4⟩ := eq 4
  simp only [iterate_succ_apply,iterate_zero_apply] at e0 e1 e2 e3 e4
  rw [e0,e1,e2,e3,e4] at e
  exact ⟨mass (projI : D → I) tip i - (m0+m1+m2+m3+m4),by omega⟩

theorem sheet_counts (x : D) (conn : Connected r s x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ Fintype.card D = 60*k ∧
    (∀ i, mass (projI : D → I) (fun _ => 1) i = k) ∧
    fixedCount ((r : D → D)^[5]) = 40*k+20 ∧
    (∑ i, cap D i)+20 = 20*k ∧ (∑ i, gap D i)+20*k=140 := by
  obtain ⟨k,ec,fib⟩ := fibre_constant r s rotI revI (projI : D → I)
    turn_bij cross_bij rot_bij.injective rev_bij.injective turnI acrossI 0 ico_paths
  rw [Fintype.card_fin] at ec
  have pos := Fintype.card_pos_iff.mpr (show Nonempty D from ⟨x⟩)
  have ub := bound x conn
  have z1 : fixedCount (r : D → D)=0 := by
    refine no_fixed_count fun y h => (ico_local (projI y)).1 ?_
    rw [←turnI,h]
  have z2 : fixedCount ((r : D → D)^[2])=0 := by
    refine no_fixed_count fun y h => (ico_local (projI y)).2.1 ?_
    change r (r y)=y at h
    rw [←turnI,←turnI,h]
  have z3 : fixedCount (s : D → D)=0 := by
    refine no_fixed_count fun y h => (ico_local (projI y)).2.2.1 ?_
    rw [←acrossI,h]
  have z4 : fixedCount ((r ∘ s) : D → D)=0 := by
    refine no_fixed_count fun y h => (ico_local (projI y)).2.2.2.1 ?_
    change r (s y)=y at h
    rw [←acrossI,←turnI,h]
  have cur := integral_curvature x conn
  have tc : (∑ i, cap D i)+fixedCount ((r : D → D)^[5])=Fintype.card D := by
    unfold cap
    rw [mass_total,fix_sum,←sum_add_distrib]
    change (∑ x : D, (centre x + tip x))=_
    simp [flag_sum]
  have tg : (∑ i, gap D i)+5*Fintype.card D=7*fixedCount ((r : D → D)^[5]) := by
    unfold gap
    rw [mass_total]
    exact total_deficit
  exact ⟨k,by omega,by omega,ec,fib,by omega,by omega,by omega⟩

/-- An odd common degree forces all face bounds to be tight up to one. -/
lemma face_odd {k : ℕ} (odd : k%2=1)
    (fib : ∀ i, mass (projI : D → I) (fun _ => 1) i = k)
    (tot : (∑ i, cap D i)+20 = 20*k) (i : I) :
    cap D i + cap D (revI i) + cap D (revI (rotI i)) + 1 = k := by
  let f := fun j => cap D j + cap D (revI j) + cap D (revI (rotI j)) + 1
  have le (j : I) : f j ≤ k := by
    obtain ⟨a,ea⟩ := cap_even (D:=D) j
    obtain ⟨b,eb⟩ := cap_even (D:=D) (revI j)
    obtain ⟨c,ec⟩ := cap_even (D:=D) (revI (rotI j))
    have bound := face_bound (D:=D) j
    rw [fib] at bound
    dsimp only [f]
    omega
  have equal : (∑ j, f j) = ∑ _ : I, k := by
    dsimp only [f]
    simp only [sum_add_distrib,shiftSum rot_bij (fun j => cap D (revI j)),
      shiftSum rev_bij (cap D),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  change f i=k
  apply le_antisymm (le i)
  by_contra! gt
  exact (ne_of_lt (sum_lt_sum (s:=univ) (f:=f) (g:=fun _ => k)
    (fun j _ => le j) ⟨i,mem_univ i,gt⟩)) equal

/-- Going around a pentagon, a sequence with constant adjacent sums is
constant. Reverse any edge to compare its two endpoints. -/
lemma odd_degree {k : ℕ} (odd : k%2=1) (lim : k≤7)
    (fib : ∀ i, mass (projI : D → I) (fun _ => 1) i = k)
    (tot : (∑ i, cap D i)+20 = 20*k) : k=1 ∨ k=7 := by
  have edge (j : I) : cap D j + 2*cap D (revI j) + 1=k := by
    have eq := face_odd odd fib tot
    have a := eq j
    have b := eq (rotI j)
    have c := eq (rotI (rotI j))
    have d := eq (rotI (rotI (rotI j)))
    have e := eq (rotI (rotI (rotI (rotI j))))
    have h : rotI (rotI (rotI (rotI (rotI j))))=j := (ico j).1
    simp only [cap_step,h] at b c d e
    omega
  have a := edge 0
  have b := edge (revI 0)
  rw [(ico 0).2.1] at b
  obtain ⟨_,q⟩ := cap_even (D:=D) 0
  omega

/-- Three distinct deficient vertices in a single face force fifteen
positive (hence at least two) fibre counts. -/
lemma excess (e : 0 < ∑ i, gap D i) : 30 ≤ ∑ i, gap D i := by
  have aux : ∃ x : D, 0 < deficit x := by
    by_contra! h
    have z (x : D) : deficit x=0 := Nat.eq_zero_of_le_zero (h x)
    unfold gap at e
    rw [mass_total] at e
    simp [z] at e
  have lower (x : D) (h : Interior x) : 2 ≤ gap D (projI x) := by
    have w : deficit x ≤ gap D (projI x) := mass_pos _ _ x
    have g := interior_def h
    obtain ⟨m,hm⟩ := gap_even (D:=D) (projI x)
    omega
  obtain ⟨x,hx⟩ := aux
  obtain ⟨y,hy,hl⟩ := two_internal hx
  have a := lower (s y) (rev_interior hy)
  have b := lower (s (l y)) (rev_interior hl)
  rw [acrossI] at a
  rw [acrossI,←(ordinal_facts hy.1).2.2.2] at b
  have eq : projI (r (r (r (r y))))=rotI^[4] (projI y) := propagate turnI 4 y
  rw [eq] at b
  exact patch_min (gap D) gap_step (projI y) (lower y hy) a b

theorem sheet_degree (x : D) (conn : Connected r s x) :
    ∃ k : ℕ, (k=1 ∨ k=2 ∨ k=4 ∨ k=7) ∧ Fintype.card D = 60*k ∧
      fixedCount ((r : D → D)^[5]) = 40*k+20 := by
  obtain ⟨k,lo,hi,ct,fib,w,tot,gs⟩ := sheet_counts x conn
  refine ⟨k,?_,ct,w⟩
  by_cases odd : k%2=1
  · have := odd_degree odd hi fib tot
    omega
  by_cases six : k=6
  · have := excess (D:=D) (by omega)
    omega
  omega

end PlaneSix.Darts
end

/-! The simultaneous orbit above a given dart. Projection onto the original
orbit has constant degree and both preserves and reflects ordinariness. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open PlaneSix.DiscreteCurvature
open PlaneSix.DiscreteCurvature.Triangulation
open Surface
open scoped Classical

variable {D : Type*} [Surface D] [Fintype D]

theorem double_projection (x : D) (conn : Connected r s x) :
    ∃ h k : ℕ, 0<h ∧ (k=1 ∨ k=2 ∨ k=4 ∨ k=7) ∧
      Fintype.card D*h = 60*k ∧ fixedCount ((r : D → D)^[5])*h = 40*k+20 := by
  let R : D × I → D × I := fun y => (r y.1,rotI y.2)
  let S : D × I → D × I := fun y => (s y.1,revI y.2)
  have rot (z) : R^[5] z = (r^[5] z.1, z.2) := Prod.ext rfl (ico _).1
  have ten (z) : R^[10] z = z := by
    rw [show 10=5+5 by rfl,iterate_add_apply,rot,rot]
    exact Prod.ext (rotate_ten _) rfl
  have two : Involutive S := fun z => Prod.ext (edge_involution _) (ico _).2.1
  have tri (z) : (R ∘ S)^[3] z = z := Prod.ext (triangle _) (ico _).2.2.1
  have sep (z) : R^[5] z=z ∨ R^[5] (S z)=S z := by
    rw [rot,rot]
    exact (no_adjacent_centers z.1).imp (fun e => Prod.ext e rfl) (fun e => Prod.ext e rfl)
  let P := {y | Relation.ReflTransGen (fun a b => b=R a ∨ b=S a) (x,0) y}
  let U : P → P := fun a => ⟨R a.val,a.property.tail (Or.inl rfl)⟩
  let W : P → P := fun a => ⟨S a.val,a.property.tail (Or.inr rfl)⟩
  let a : P := ⟨(x,0),.refl⟩
  have reach : Connected U W a := by
    rintro ⟨y,hy⟩
    change Relation.ReflTransGen (fun a b => b=R a ∨ b=S a) (x,0) y at hy
    induction hy with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with rfl|rfl
      · exact ih.tail (Or.inl rfl)
      · exact ih.tail (Or.inr rfl)
  letI : Surface P := {
    r := U
    s := W
    rotate_ten := fun u => Subtype.ext (ten u.val)
    edge_involution := fun u => Subtype.ext (two u.val)
    triangle := fun u => Subtype.ext (tri u.val)
    no_adjacent_centers := fun u =>
      (sep u.val).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h) }
  letI : Fintype P := (Set.toFinite P).fintype
  letI : Over P := {
    projI := fun u => u.val.2
    turnI := fun u => rfl
    acrossI := fun u => rfl }
  obtain ⟨k,hk,size,normals⟩ := sheet_degree a reach
  let p : P → D := fun u => u.val.1
  obtain ⟨h,sz,fib⟩ := fibre_constant (r : P → P) s r s p turn_bij cross_bij
    turn_bij.injective cross_bij.injective (fun _ => rfl) (fun _ => rfl) x conn
  have refl (u : P) : U^[5] u=u ↔ r^[5] (p u)=p u := by
    refine ⟨fun e => congrArg p e,fun e => Subtype.ext ?_⟩
    change R^[5] u.val=u.val
    rw [rot]
    exact Prod.ext e rfl
  have counts := fixed_projection p (U^[5]) (r^[5]) refl fib
  have pos : 0<h := by
    have w : 0<Fintype.card P := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [sz] at w
    exact Nat.pos_of_mul_pos_left w
  exact ⟨h,k,pos,hk,sz.symm.trans size,counts.symm.trans normals⟩

end PlaneSix.Darts
end
