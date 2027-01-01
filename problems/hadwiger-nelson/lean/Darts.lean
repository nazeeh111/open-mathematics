import DiscreteCurvature
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A bound on the number of darts. The Euler estimate uses an injective
encoding of three families of integer labels, with two marked values.
This avoids any assumptions on embeddings or on distinct face vertices. -/

noncomputable section
namespace PlaneSix.Darts
open Function Finset
open scoped Classical
variable {D : Type*}

def circle (f : D → D) (x : D) := {y | ∃ i : ℕ, f^[i] x = y}
abbrev Cycles (f : D → D) := ↥(Set.range (circle f))
def cl (f : D → D) (x : D) : Cycles f := ⟨circle f x,x,rfl⟩

lemma cl_onto (f : D → D) (y : Cycles f) : ∃ x, cl f x = y := by
  obtain ⟨x,h⟩ := y.property
  exact ⟨x,Subtype.ext h⟩

lemma cl_same {f : D → D} {n : ℕ} (hn : n>0) (p : ∀ x, f^[n] x = x) (x : D) :
    cl f (f x) = cl f x := by
  apply Subtype.ext
  ext y
  change (∃ k : ℕ, f^[k] (f x) = y) ↔ ∃ k : ℕ, f^[k] x = y
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,h⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k+(n-1),?_⟩
    rw [iterate_add_apply, ← iterate_succ_apply, show (n-1).succ = n by omega, p]

lemma periodic_bijective {f : D → D} {n : ℕ} (hn : 0<n) (p : ∀ x, f^[n] x=x) :
    Bijective f := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨f^[n-1],fun x => ?_,fun x => ?_⟩
  · rw [←iterate_succ_apply,show (n-1).succ = n by omega,p]
  · rw [←iterate_succ_apply' f (n-1) x,show (n-1).succ = n by omega,p]

def Connected (r s : D → D) (x : D) : Prop :=
  ∀ y, Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y

lemma constant_on {r s : D → D} {x : D} (h : Connected r s x) (v : D → ℤ)
    (init : v x = 0) (hr : ∀ a, v (r a)=v a) (hs : ∀ a, v (s a)=v a) : ∀ a, v a = 0 := by
  intro a
  induction h a with
  | refl => exact init
  | tail _ e ih =>
    rcases e with rfl | rfl
    · rw [hr,ih]
    · rw [hs,ih]

variable [Fintype D]

instance cycleType (f : D → D) : Fintype (Cycles f) := (Set.finite_range (circle f)).fintype

lemma shiftSum {E M : Type*} [Fintype E] [AddCommMonoid M]
    {f : E → E} (p : Bijective f) (u : E → M) : ∑ x, u (f x) = ∑ x, u x :=
  Fintype.sum_bijective f p _ _ (fun _ => rfl)

/-- Vertex and edge labels are orthogonal to face differences. -/
lemma separation {r s : D → D} {x : D} (h : Connected r s x)
    (pr : Bijective r) (ps : Involutive s)
    (u v w : D → ℤ) (hu : ∀ i, u (r i) = u i) (hv : ∀ i, v (s i) = v i)
    (hw : ∀ i, w (r (s i)) = w i) (ub : u x = 0) (wb : w x = 0)
    (hz : ∀ i, u i + v i + w i - w (s i) = 0) :
    (∀ i, u i = 0) ∧ (∀ i, v i = 0) ∧ (∀ i, w i = 0) := by
  have su : ∑ i, u i * w (s i) = ∑ i, u i * w i := by
    calc
      _ = ∑ i, u (s i) * w i := by
        symm
        simpa only [ps _] using (shiftSum ps.bijective (fun i => u i * w (s i)))
      _ = ∑ i, u (r (s i)) * w (r (s i)) := by simp only [hu,hw]
      _ = _ := shiftSum (pr.comp ps.bijective) (fun i => u i * w i)
  have sv : ∑ i, v i * w (s i) = ∑ i, v i * w i := by
    simpa only [hv] using (shiftSum ps.bijective (fun i => v i * w i))
  have sq : ∑ i, (w i-w (s i))^2 = 0 := by
    calc
      _ = ∑ i, (u i*w (s i) + v i*w (s i) - (u i*w i + v i*w i)) := by
        refine sum_congr rfl fun i _ => ?_
        linear_combination (w i-w (s i)) * hz i
      _ = _ := by rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,su,sv,sub_self]
  have ws (i : D) : w (s i)=w i := by
    have t := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun j => (w j-w (s j))^2) (fun _ _ => sq_nonneg _)).mp sq i (mem_univ _)
    nlinarith
  have wm := constant_on h w wb (fun i => by simpa only [ps _,ws] using hw (s i)) ws
  have um := constant_on h u ub hu (fun i => by
    have a := hz (s i)
    simp only [hv,ws] at a
    have b := hz i
    rw [ws] at b
    omega)
  exact ⟨um, fun i => by have := hz i; rw [um,ws] at this; omega, wm⟩

def encode {r s : D → D} (x : D) (k : ℕ)
    (a : (Cycles r → Fin k) × (Cycles s → Fin k) × (Cycles (r ∘ s) → Fin k)) :
    (D → Fin (4*k)) × Fin k × Fin k :=
  (fun i => ⟨(a.1 (cl r i)).val + (a.2.1 (cl s i)).val +
      (a.2.2 (cl (r ∘ s) i)).val + (k-1-(a.2.2 (cl (r ∘ s) (s i))).val), by omega⟩,
   a.1 (cl r x),a.2.2 (cl (r ∘ s) x))

lemma euler {r s : D → D} {x : D} (conn : Connected r s x)
    (hr : ∀ i, r^[10] i=i) (hs : Involutive s) (ht : ∀ i, (r ∘ s)^[3] i=i) :
    Fintype.card (Cycles r) + Fintype.card (Cycles s) + Fintype.card (Cycles (r ∘ s))
      ≤ Fintype.card D + 2 := by
  let k := 4 ^ Fintype.card D + 1
  have inj : Injective (@encode D r s x k) := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ he
    have ends := congrArg Prod.snd he
    have tags := congrArg Prod.fst he
    dsimp only [encode] at ends tags
    have ⟨i1,i2⟩ := Prod.mk.inj ends
    let u := fun i => ((a (cl r i)).val : ℤ) - (d (cl r i)).val
    let v := fun i => ((b (cl s i)).val : ℤ) - (e (cl s i)).val
    let w := fun i => ((c (cl (r ∘ s) i)).val : ℤ) - (g (cl (r ∘ s) i)).val
    have uu (i) : u (r i)=u i := by dsimp [u]; rw [cl_same (by decide : 0<10) hr]
    have vv (i) : v (s i)=v i := by dsimp [v]; rw [cl_same (by decide : 0<2) (fun i => hs i : ∀ i, s^[2] i=i)]
    have ww (i) : w (r (s i))=w i := by
      change w ((r ∘ s) i)=w i
      unfold w
      rw [cl_same (by decide : 0<3) ht]
    have t : ∀ i, u i + v i + w i - w (s i) = 0 := by
      intro i
      have h := congrArg Fin.val (congrFun tags i)
      dsimp only [u,v,w] at *
      omega
    obtain ⟨pu,pv,pw⟩ := separation conn (periodic_bijective (by decide : 0<10) hr) hs u v w uu vv ww
      (by dsimp [u];rw [i1,sub_self]) (by dsimp [w];rw [i2,sub_self]) t
    have eq {f : D → D} (p q : Cycles f → Fin k)
        (zero : ∀ i, ((p (cl f i)).val : ℤ) - (q (cl f i)).val = 0) : p=q := by
      funext z
      obtain ⟨i,rfl⟩ := cl_onto f z
      apply Fin.ext
      have := zero i
      omega
    rw [eq a d pu, eq b e pv, eq c g pw]
  have card := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at card
  rw [←mul_assoc, ←pow_add, ←pow_add,mul_pow,mul_assoc,←pow_two,←pow_add] at card
  by_contra! big
  have p : 0 < k := Nat.succ_pos _
  have b := Nat.pow_le_pow_right p (show Fintype.card D + 2 + 1 ≤ _ from big)
  have dlt : 4 ^ Fintype.card D < k := Nat.lt_succ_self _
  rw [pow_succ,mul_comm] at b
  exact (not_lt_of_ge (b.trans card)) (Nat.mul_lt_mul_of_pos_right dlt (Nat.pow_pos p))


lemma fiber_count (f : D → D) (p : ℕ)
    (w : D → ℕ) (cost : ∀ c : Cycles f, ∃ x : D, cl f x = c ∧ ∃ m : ℕ,
      0 < m ∧ f^[m] x=x ∧ ∀ y, cl f y=c → m*w y ≤ p) :
    (∑ y, w y) ≤ p * Fintype.card (Cycles f) := by
  have bound (c : Cycles f) : ∑ y ∈ univ.filter (fun z => cl f z = c), w y ≤ p := by
    obtain ⟨x,hc,m,hm,ht,le⟩ := cost c
    let B := univ.filter (fun z => cl f z=c)
    have card : B.card ≤ m := by
      have sub : B ⊆ (range m).image (fun i => f^[i] x) := by
        intro z hz
        have cz := (mem_filter.mp hz).2
        have hv := congrArg Subtype.val (hc.trans cz.symm)
        change circle f x = circle f z at hv
        have e : ∃ i : ℕ, f^[i] x = z := by
          change z ∈ circle f x
          rw [hv]
          exact ⟨0,rfl⟩
        have sm : Nat.find e < m := by
          by_contra! he
          have h := Nat.find_spec e
          rw [← Nat.sub_add_cancel he,iterate_add_apply,ht] at h
          have := Nat.find_min' e h
          omega
        exact mem_image.mpr ⟨Nat.find e,mem_range.mpr sm,Nat.find_spec e⟩
      exact (card_le_card sub).trans (card_image_le.trans (by rw [card_range]))
    have hp : m*(∑ y ∈ B, w y) ≤ m*p := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _ ∈ B, p := sum_le_sum fun y h => le y (mem_filter.mp h).2
        _ = B.card*p := by simp
        _ ≤ _ := Nat.mul_le_mul_right p card
    exact Nat.le_of_mul_le_mul_left hp hm
  have total := sum_le_sum (s := univ) (fun c _ => bound c)
  rw [sum_fiberwise_of_maps_to (g := cl f) (fun i _ => mem_univ _) w] at total
  simpa [mul_comm] using total

open PlaneSix.DiscreteCurvature.Triangulation
open Surface
variable [Surface D]

def tip (x : D) : ℕ := if Normal x then 1 else 0

def special (x : D) : ℕ := 1 - tip (s x)

omit [Fintype D] in
lemma no_pair (x : D) : special x + special (r x) ≤ 1 := by
  have e : Adj x (r x) := .inl rfl
  obtain ⟨z,p,q⟩ := e.close
  have h : Normal (s x) ∨ Normal (s (r x)) := by
    rcases no_adjacent_centers z with a|a
    · exact .inl (p.same.symm.normal a)
    · exact .inr (q.same.symm.normal a)
  unfold special tip
  rcases h with h|h <;> rw [if_pos h] <;> omega

omit [Fintype D] in
lemma local_bound (x : D) :
    special x + special (r x) + special (r (r x)) +
    special (r (r (r x))) + special (r (r (r (r x)))) ≤ 2 * tip x := by
  by_cases n : Normal x
  · have p := no_pair x
    have q := no_pair (r x)
    have t := no_pair (r (r x))
    have u := no_pair (r (r (r x)))
    have v := no_pair (r (r (r (r x))))
    change r (r (r (r (r x)))) = x at n
    rw [n] at v
    have tx : tip x = 1 := if_pos n
    omega
  · have z (i : ℕ) : special (r^[i] x) = 0 := by
      have e : SameVertex x (r^[i] x) := ⟨i,rfl⟩
      have h := across (mt e.symm.normal n)
      simp only [special,tip,if_pos h,Nat.sub_self]
    change special (r^[0] x) + special (r^[1] x) + special (r^[2] x) +
       special (r^[3] x) + special (r^[4] x) ≤ 2 * tip x
    rw [z 0,z 1,z 2,z 3,z 4]
    omega

lemma normal_count : 5 * Fintype.card D ≤ 7 * (∑ x : D, tip x) := by
  have bij : Bijective (r : D → D) := periodic_bijective (by decide : 0<10) rotate_ten
  have cyc (f : D → ℕ) := shiftSum bij f
  have ax := sum_le_sum (s := univ) (fun x _ => local_bound (x : D))
  simp only [sum_add_distrib,←mul_sum] at ax
  rw [cyc special,cyc (fun x => special (r x)),cyc special,
      cyc (fun x => special (r (r x))),cyc (fun x => special (r x)),cyc special,
      cyc (fun x => special (r (r (r x)))),cyc (fun x => special (r (r x))),
      cyc (fun x => special (r x)),cyc special] at ax
  have tt : (∑ x : D, special x) + (∑ x : D, tip x) = Fintype.card D := by
    rw [←shiftSum (edge_involution : Involutive (s : D → D)).bijective tip,←sum_add_distrib]
    have two (x : D) : special x + tip (s x) = 1 := by
      unfold special tip
      split <;> decide
    simp [two]
  omega

theorem bound (x : D) (conn : Connected r s x) : Fintype.card D ≤ 420 := by
  have e := euler conn rotate_ten edge_involution triangle
  have sv := normal_count (D := D)
  have h2 : Fintype.card D ≤ 2 * Fintype.card (Cycles (s : D → D)) := by
    have h := fiber_count (s : D → D) 2 (fun _ => 1)
      (by
        intro c
        obtain ⟨z,hz⟩ := cl_onto s c
        exact ⟨z,hz,2,by decide,edge_involution z,fun _ _ => by simp⟩)
    simpa using h
  have h3 : Fintype.card D ≤ 3 * Fintype.card (Cycles ((r ∘ s) : D → D)) := by
    have h := fiber_count ((r ∘ s) : D → D) 3 (fun _ => 1)
      (by
        intro c
        obtain ⟨z,hz⟩ := cl_onto (r ∘ s) c
        exact ⟨z,hz,3,by decide,triangle z,fun _ _ => by simp⟩)
    simpa using h
  have h10 : Fintype.card D + (∑ y : D, tip y) ≤ 10 * Fintype.card (Cycles (r : D → D)) := by
    have h := fiber_count (r : D → D) 10 (fun x => 1 + tip x)
      (by
        intro c
        by_cases q : ∃ z : D, cl r z=c ∧ Normal z
        · obtain ⟨z,hz,hn⟩ := q
          refine ⟨z,hz,5,by decide,hn,fun y _ => ?_⟩
          dsimp only [tip]
          split <;> decide
        · obtain ⟨z,hz⟩ := cl_onto r c
          refine ⟨z,hz,10,by decide,rotate_ten z,fun y hy => ?_⟩
          have : ¬ Normal y := fun t => q ⟨y,hy,t⟩
          simp [tip,this])
    simpa [sum_add_distrib] using h
  omega


end PlaneSix.Darts

namespace PlaneSix.Darts
open Function
open PlaneSix.DiscreteCurvature
open PlaneSix.DiscreteCurvature.Triangulation
open scoped Classical

/-- Every orbit of this possibly infinite action has at most 420 darts. -/
theorem orbit_bound {α : Type*} (r s : α → α) (hr : ∀ x, r^[10] x=x)
    (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x)
    (hn : ∀ x, r^[5] x=x ∨ r^[5] (s x)=s x) (x : α) :
    ∃ V : Finset α, V.card ≤ 420 ∧ ∀ y,
      y ∈ V ↔ Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y := by
  let P := { y | Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y }
  have hp : P.Finite := finite_orbit r s hr hs ht hn x
  let R : P → P := fun a => ⟨r a.val,a.property.tail (Or.inl rfl)⟩
  let S : P → P := fun a => ⟨s a.val,a.property.tail (Or.inr rfl)⟩
  let a : P := ⟨x,.refl⟩
  have conn : Connected R S a := by
    rintro ⟨y,hy⟩
    change Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y at hy
    induction hy with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with rfl|rfl
      · exact ih.tail (Or.inl rfl)
      · exact ih.tail (Or.inr rfl)
  letI : Surface P := {
    r := R
    s := S
    rotate_ten := fun u => Subtype.ext (hr u.val)
    edge_involution := fun u => Subtype.ext (hs u.val)
    triangle := fun u => Subtype.ext (ht u.val)
    no_adjacent_centers := fun u =>
      (hn u.val).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h) }
  letI : Fintype P := hp.fintype
  have h := bound a conn
  refine ⟨hp.toFinset, ?_, fun y => hp.mem_toFinset⟩
  rwa [Set.Finite.toFinset_eq_toFinset, Set.toFinset_card]

end PlaneSix.Darts
