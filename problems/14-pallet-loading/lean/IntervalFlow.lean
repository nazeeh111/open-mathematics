import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! Integral rounding for interval multiplicities, via unit flows.
The directed edges can have equal endpoints and can be repeated. -/
namespace PalletLoading.Rounding
open Finset
section

variable {E V : Type} [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

def tag (x y : V) : ℤ := if x=y then 1 else 0

def net (T : Finset E) (x : V) : ℤ :=
  ∑ i ∈ T, (tag (l i) x - tag (r i) x)

inductive Walk (S : Finset E) (x : V) : V → Finset E → Prop where
  | start : Walk S x x S
  | add {T : Finset E} (i : E) (p : Walk S x (l i) T) (h : i ∉ T) :
      Walk S x (r i) (insert i T)
  | drop {T : Finset E} (i : E) (p : Walk S x (r i) T) (h : i ∈ T) :
      Walk S x (l i) (T.erase i)

variable {l r} {S T : Finset E} {x y : V}

omit [DecidableEq V] in
private lemma unchanged {w : V} (p : Walk l r S x y T)
    (out : ¬∃ U, Walk l r S x w U) (j : E) (hw : l j=w ∨ r j=w) :
    j ∈ T ↔ j ∈ S := by
  induction p with
  | start => rfl
  | @add T i p h ih =>
    have ne : j ≠ i := by
      rintro rfl
      rcases hw with a|a
      · exact out ⟨T, a ▸ p⟩
      · exact out ⟨_, a ▸ p.add _ h⟩
    simpa [ne] using ih
  | @drop T i p h ih =>
    have ne : j ≠ i := by
      rintro rfl
      rcases hw with a|a
      · exact out ⟨_, a ▸ p.drop _ h⟩
      · exact out ⟨T, a ▸ p⟩
    simpa [ne] using ih

private theorem change (p : Walk l r S x y T) (w : V) :
    net l r T w = net l r S w + tag x w - tag y w := by
  induction p with
  | start => omega
  | @add T i p h ih =>
    unfold net at *
    rw [sum_insert h]
    omega
  | @drop T i p h ih =>
    unfold net at *
    have a := add_sum_erase T (fun i => tag (l i) w-tag (r i) w) h
    change (tag (l i) w-tag (r i) w)+
        (∑ j ∈ T.erase i, (tag (l j) w-tag (r j) w)) =
        ∑ j ∈ T, (tag (l j) w-tag (r j) w) at a
    linarith only [ih,a]

omit [DecidableEq E] in
private lemma cut (l r : E → V) (S : Finset E) (U : Finset V) :
    ∑ x ∈ U, net l r S x =
      ∑ i ∈ S, ((if l i ∈ U then (1 : ℤ) else 0)-(if r i ∈ U then 1 else 0)) := by
  unfold net
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [sum_sub_distrib, tag]

variable [Fintype V] [Fintype E]

private lemma augment (S : Finset E) (d : V → ℤ)
    (cuts : ∀ U : Finset V, ∑ y ∈ U, d y ≤
      ∑ i : E, if l i ∈ U ∧ r i ∉ U then (1 : ℤ) else 0)
    (x : V) (hx : net l r S x < d x) :
    ∃ y T, Walk l r S x y T ∧ d y < net l r S y := by
  classical
  let U := univ.filter fun y => ∃ T, Walk l r S x y T
  have hu (y : V) : y ∈ U ↔ ∃ T, Walk l r S x y T := by simp [U]
  have pos (i : E) (a : l i ∈ U) (b : r i ∉ U) : i ∈ S := by
    obtain ⟨T,p⟩ := (hu _).mp a
    have out := mt (hu _).mpr b
    apply (unchanged p out i (Or.inr rfl)).mp
    by_contra n
    exact out ⟨_,p.add _ n⟩
  have neg (i : E) (a : l i ∉ U) (b : r i ∈ U) : i ∉ S := by
    obtain ⟨T,p⟩ := (hu _).mp b
    have out := mt (hu _).mpr a
    intro hi
    exact out ⟨_,p.drop _ ((unchanged p out i (Or.inl rfl)).mpr hi)⟩
  have bound := cuts U
  have eq : ∑ y ∈ U, net l r S y =
      ∑ i : E, if l i ∈ U ∧ r i ∉ U then (1 : ℤ) else 0 := by
    rw [cut]
    conv_lhs =>
      rw [← show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases a : l i ∈ U <;> by_cases b : r i ∈ U
    · simp [a,b]
    · simp [a,b,pos i a b]
    · simp [a,b,neg i a b]
    · simp [a,b]
  rw [← eq] at bound
  by_contra! no
  have le (y : V) (hy : y ∈ U) : net l r S y ≤ d y := by
    obtain ⟨T,p⟩ := (hu y).mp hy
    exact no y T p
  exact (not_lt_of_ge bound) (sum_lt_sum le ⟨x,(hu x).mpr ⟨S,.start⟩,hx⟩)

private theorem subflow (d : V → ℤ)
    (cuts : ∀ U : Finset V, ∑ y ∈ U, d y ≤
      ∑ i : E, if l i ∈ U ∧ r i ∉ U then (1 : ℤ) else 0)
    (balance : ∑ y : V, d y = 0) : ∃ S, ∀ v, net l r S v = d v := by
  classical
  let loss := fun S v => max (d v - net l r S v) 0
  obtain ⟨S,_,least⟩ := exists_min_image (univ : Finset (Finset E))
      (fun S => ∑ v : V, loss S v) univ_nonempty
  have enough (x : V) : d x ≤ net l r S x := by
    by_contra! hx
    obtain ⟨y,T,p,hy⟩ := augment S d cuts x hx
    have ne : x≠y := by rintro rfl; omega
    have mono (v : V) : loss T v ≤ loss S v := by
      unfold loss
      rw [change p]
      by_cases e : y=v
      · subst v
        simp only [tag,if_pos rfl,if_neg ne]
        omega
      · simp only [tag, if_neg e]
        split <;> omega
    have atx : loss T x < loss S x := by
      unfold loss
      rw [change p]
      simp only [tag,if_pos rfl,if_neg (Ne.symm ne),if_true]
      have q : 0 ≤ d x - net l r S x := sub_nonneg.mpr hx.le
      rw [max_eq_left q]
      apply max_lt <;> omega
    exact not_lt_of_ge (least T (mem_univ T))
      (sum_lt_sum (fun v _ => mono v) ⟨x,mem_univ _,atx⟩)
  refine ⟨S,fun v => le_antisymm ?_ (enough v)⟩
  apply le_of_not_gt
  intro above
  have lt : (∑ v, d v) < ∑ v, net l r S v :=
    sum_lt_sum (fun x _ => enough x) ⟨v,mem_univ _,above⟩
  rw [balance,cut] at lt
  simp at lt

/-- A constant surplus beta < z can be discarded before exact division. -/
theorem round_net (d : V → ℤ) (s t : V) {z β : ℤ} (hz : 0 ≤ β) (hb : β < z)
    (profile : ∀ v, net l r univ v = z*d v + β*(tag s v-tag t v)) :
    ∃ S, ∀ v, net l r S v = d v := by
  have h (U : Finset V) : (∑ v ∈ U, net l r univ v) =
      z*(∑ v ∈ U, d v)+β*((if s ∈ U then 1 else 0)-(if t ∈ U then 1 else 0)) := by
    simp_rw [profile]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    simp [sum_sub_distrib,tag]
  apply subflow
  · intro U
    let c := fun i => if l i ∈ U ∧ r i ∉ U then (1 : ℤ) else 0
    have lower : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => by unfold c; split <;> omega
    have upper : (∑ v ∈ U, net l r univ v) ≤ ∑ i, c i := by
      rw [cut]
      apply sum_le_sum
      intro i _
      unfold c
      by_cases a : l i ∈ U <;> by_cases b : r i ∈ U <;> simp [a,b]
    have extra : -β ≤ β*((if s ∈ U then 1 else 0)-(if t ∈ U then 1 else 0)) := by
      split_ifs <;> simp <;> omega
    change (∑ v ∈ U, d v) ≤ ∑ i, c i
    by_contra! bad
    have step := mul_le_mul_of_nonneg_left (show (∑ i, c i)+1 ≤ ∑ v ∈ U, d v by omega)
        (show 0 ≤ z by omega)
    have one := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) lower
    linarith only [step,one,h U,upper,extra,hb]
  · have a := h univ
    rw [cut] at a
    have q : z*(∑ v, d v) = 0 := by simpa [eq_comm] using a
    exact (mul_eq_zero.mp q).resolve_left (by omega)

/-- Extract one unit of a scaled demand at no more than the average
cost. Integer costs may even have either sign. -/
theorem cheap (l r : E → V) (x : V) (d : V → ℤ) (cost : E → ℤ)
    (m : ℕ) (h : 0 < m) (total : ∀ v, net l r univ v = m*d v) :
    ∃ S, (∀ v, net l r S v = d v) ∧ (m:ℤ)*(∑ i ∈ S, cost i) ≤ ∑ i, cost i := by
  induction m generalizing r cost with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n
      exact ⟨univ, by simpa using total, by simp⟩
    obtain ⟨S,f⟩ := round_net (l:=l) (r:=r) d x x
        (z:=↑(n+1 : ℕ)) (β:=0) le_rfl (by omega)
        (fun v => by simp only [zero_mul, add_zero, total])
    by_cases p : (↑(n+1:ℕ):ℤ)*(∑ i ∈ S, cost i) ≤ ∑ i, cost i
    · exact ⟨S,f,p⟩
    let r' := fun i => if i ∈ S then l i else r i
    let c' := fun i => if i ∈ S then (0:ℤ) else cost i
    have h1 (v : V) : net l r' univ v = net l r univ v - net l r S v := by
      unfold net
      conv_rhs =>
        rhs
        rw [← show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_filter]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [r', hi]
    have h2 (v : V) : net l r' univ v = n*d v := by
      rw [h1,total,f,Nat.cast_succ,add_mul,one_mul]
      omega
    obtain ⟨A,g,b⟩ := ih r' c' (by omega) h2
    have c : (∑ i, c' i) = (∑ i, cost i) - ∑ i ∈ S, cost i := by
      conv_rhs =>
        rhs
        rw [← show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_filter]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [c', hi]
    refine ⟨A.filter (fun i => i ∉ S), ?_, ?_⟩
    · intro v
      rw [← g v]
      unfold net
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [r', hi]
    · have e : (∑ i ∈ A.filter (fun i => i ∉ S), cost i) = ∑ i ∈ A, c' i := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [c', hi]
      rw [e,Nat.cast_succ,add_mul,one_mul]
      rw [Nat.cast_succ,add_mul,one_mul] at p
      rw [c] at b
      have sm : (∑ i ∈ A, c' i) < ∑ i ∈ S, cost i := by
        apply lt_of_not_ge
        intro he
        have k := mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℤ) by omega)
        omega
      omega

end

section
variable {E V : Type} [LinearOrder V] [Fintype V] [Fintype E]

private def initial (v : V) := univ.filter fun u => u ≤ v

private lemma div_steps (d : V → ℤ) (z : ℤ)
    (p : ∀ v, z ∣ ∑ x ∈ initial v, d x) (v : V) : z ∣ d v := by
  suffices a : ∀ n : ℕ, ∀ x : V, (initial x).card = n → z ∣ d x from a _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    have ex : x ∈ initial x := by simp [initial]
    have sub : z ∣ ∑ u ∈ (initial x).erase x, d u := by
      apply dvd_sum
      intro u hu
      have l : u < x := by
        have h := mem_erase.mp hu
        exact lt_of_le_of_ne (mem_filter.mp h.2).2 h.1
      have sm : initial u ⊂ initial x := by
        refine ⟨fun w e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.trans l.le⟩,?_⟩
        intro inc
        exact (not_le_of_gt l) (mem_filter.mp (inc ex)).2
      exact ih _ (by rw [← hx]; exact card_lt_card sm) u rfl
    have e := dvd_sub (p x) sub
    rwa [← add_sum_erase _ _ ex, add_sub_cancel_right] at e

def mult (l r : E → V) (S : Finset E) (v : V) : ℤ :=
  ∑ i ∈ S, if l i ≤ v ∧ v < r i then (1 : ℤ) else 0

omit [Fintype E] in
private lemma prefix_net {l r : E → V} (h : ∀ i, l i ≤ r i)
    (S : Finset E) (v : V) : (∑ x ∈ initial v, net l r S x) = mult l r S v := by
  rw [cut]
  apply sum_congr rfl
  intro i _
  have hp := h i
  simp only [initial,mem_filter,mem_univ,true_and]
  by_cases h1 : r i ≤ v
  · simp [h1,hp.trans h1,not_lt_of_ge h1]
  · have lt := lt_of_not_ge h1
    simp [h1,lt]

/-- On any finite line, a background multiplicity beta on one interval
smaller than z can be removed, with exact division of the rest by z. -/
theorem intervals (l r : E → V) (h : ∀ i, l i ≤ r i)
    (s t : V) (hs : s ≤ t) (J : V → ℤ) {z β : ℤ} (hz : 0 ≤ β) (hb : β < z)
    (w : ∀ v, mult l r univ v = z*J v + if s ≤ v ∧ v < t then β else 0) :
    ∃ S, ∀ v, mult l r S v = J v := by
  classical
  let a (x : V) := net l r univ x - β*(tag s x - tag t x)
  have pa (v : V) : (∑ x ∈ initial v, a x) = z*J v := by
    simp only [a,sum_sub_distrib,← mul_sum,prefix_net h,w]
    simp [sum_sub_distrib,tag,initial]
    by_cases h1 : t ≤ v
    · simp [h1,hs.trans h1,not_lt_of_ge h1]
    · have lt := lt_of_not_ge h1
      by_cases h2 : s ≤ v <;> simp [h1,h2,lt]
  have dv (v : V) : z ∣ a v := div_steps a z (fun x => ⟨J x,pa x⟩) v
  choose d hd using dv
  have d1 (v : V) : net l r univ v = z*d v+β*(tag s v-tag t v) := by
    rw [← hd]; unfold a; omega
  obtain ⟨S,hS⟩ := round_net d s t hz hb d1
  refine ⟨S, fun v => ?_⟩
  have e := pa v
  simp_rw [hd] at e
  rw [← mul_sum] at e
  rw [← prefix_net h, sum_congr rfl (fun x _ => hS x)]
  exact mul_left_cancel₀ (show z ≠ 0 by omega) e

/-- Coverage by directed arcs on a finite circle cut at its first position.
The winding count is coverage across the cut. A constant arc can have
equal endpoints and positive winding. -/
def cover (l r : E → V) (wind : E → ℤ) (S : Finset E) (v : V) : ℤ :=
  (∑ i ∈ S, wind i) + ∑ x ∈ initial v, net l r S x

/-- From coverage u on the initial part and u - m thereafter, extract
a subfamily with coverage w then w - 1 and m*w at most u. -/
theorem layer (l r : E → V) (wind : E → ℤ) (s t : V)
    (hs : ∀ v, s ≤ v) (m : ℕ) (hm : 0 < m) (u : ℤ)
    (profile : ∀ v, cover l r wind univ v = u - if t ≤ v then (m:ℤ) else 0) :
    ∃ S w, (m:ℤ)*w ≤ u ∧ ∀ v, cover l r wind S v = w - if t ≤ v then (1:ℤ) else 0 := by
  classical
  let d := fun v => tag s v - tag t v
  obtain ⟨y,_,mx⟩ := exists_max_image (univ : Finset V) id ⟨s,mem_univ s⟩
  have endp (i : V) : i ≤ y := mx i (mem_univ i)
  have final : initial y = univ := by ext; simp [initial,endp]
  have base : (∑ i, wind i) = u - m := by
    have p := profile y
    unfold cover at p
    rw [final,cut] at p
    simpa [endp] using p
  have demand (v : V) : (∑ i ∈ initial v, d i) =
      1 - if t ≤ v then (1:ℤ) else 0 := by
    simp [d,sum_sub_distrib,tag,initial,hs]
  have zero (v : V) : (∑ x ∈ initial v, (net l r univ x - (m:ℤ)*d x))=0 := by
    have p := profile v
    unfold cover at p
    rw [base] at p
    rw [sum_sub_distrib,← mul_sum,demand]
    by_cases e : t ≤ v <;> simp [e] at p ⊢ <;> omega
  have total (v : V) : net l r univ v = (m:ℤ)*d v := by
    have pp (x : V) : (0:ℤ) ∣ ∑ i ∈ initial x, (net l r univ i - (m:ℤ)*d i) := by
      rw [zero]
    exact sub_eq_zero.mp (zero_dvd_iff.mp (div_steps _ 0 pp v))
  obtain ⟨S,hS,price⟩ := cheap l r s d wind m hm total
  refine ⟨S,(∑ i ∈ S, wind i)+1,?_,?_⟩
  · rw [mul_add,mul_one]
    rw [base] at price
    omega
  · intro v
    unfold cover
    rw [sum_congr rfl (fun i _ => hS i),demand]
    omega

end
end PalletLoading.Rounding

#print axioms PalletLoading.Rounding.round_net
#print axioms PalletLoading.Rounding.intervals

#print axioms PalletLoading.Rounding.cheap
#print axioms PalletLoading.Rounding.layer
