import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Legendre

open Finset

variable {G D : Type} [AddCommGroup G] [AddCommGroup D]
  [Fintype G] [Fintype D] [DecidableEq D]

def corr (x : G → ℤ) (s : G) : ℤ := ∑ i, x i * x (i+s)

def project (π : G →+ D) (x : G → ℤ) (t : D) : ℤ :=
  ∑ i, if π i = t then x i else 0

theorem project_sum (π : G →+ D) (x : G → ℤ) :
    ∑ t, project π x t = ∑ i, x i :=
  (sum_comm (f := fun t i => if π i = t then x i else (0 : ℤ))).trans
    (by simp)

theorem project_corr (π : G →+ D) (x : G → ℤ) (s : D) :
    corr (project π x) s = project π (corr x) s :=
  calc
    _ = ∑ t, ∑ i, if π i = t then x i * project π x (t+s) else 0 :=
      sum_congr rfl fun t _ => by simp [project, sum_mul, ite_mul]
    _ = ∑ i, x i * project π x (π i+s) := sum_comm.trans (by simp)
    _ = ∑ i, ∑ j, if π j = π i + s then x i * x j else 0 :=
      sum_congr rfl fun i _ => by simp [project, mul_sum, mul_ite]
    _ = ∑ i, ∑ r, if π r = s then x i * x (i+r) else 0 :=
      sum_congr rfl fun i _ =>
        (Equiv.sum_comp (Equiv.addLeft i)
          (fun j => if π j = π i + s then x i * x j else (0:ℤ))).symm.trans
            (by simp)
    _ = _ := sum_comm.trans (sum_congr rfl fun r _ =>
      if h : π r = s then by simp [h, corr] else by simp [h])

/-- The original, unrestricted problem. -/
def IsPair (a b : ZMod 333 → ℤ) : Prop :=
  (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧
  (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
  ∀ s, s ≠ 0 → corr a s + corr b s = -2

def Exists333 : Prop := ∃ a b, IsPair a b

omit [Fintype D] in
theorem proj_add (π : G →+ D) (x y : G → ℤ) (s : D) :
    project π (fun i => x i + y i) s = project π x s + project π y s :=
  (sum_congr rfl fun i _ =>
    show (if π i = s then x i + y i else 0) =
      (if π i = s then x i else 0) + (if π i = s then y i else 0) from
      if h : π i = s then by simp [h] else by simp [h]).trans sum_add_distrib

theorem sign_energy (x : ZMod 333 → ℤ) (hs : ∀ i, x i = 1 ∨ x i = -1) :
    corr x 0 = 333 :=
  calc
    _ = ∑ _ : ZMod 333, (1:ℤ) :=
      sum_congr rfl fun i _ =>
        (hs i).elim (fun h => by simp [h]) (fun h => by simp [h])
    _ = _ := by simp [ZMod.card]

theorem pair_corr {a b : ZMod 333 → ℤ} (H : IsPair a b) (i : ZMod 333) :
    corr a i + corr b i = (if i = 0 then 668 else 0) + (-2) :=
  if h : i = 0 then h.symm ▸
    show corr a 0 + corr b 0 = (if (0:ZMod 333)=0 then 668 else 0) + (-2) from
      by simp [sign_energy a (fun j => (H.1 j).1), sign_energy b (fun j => (H.1 j).2)]
  else by simp [h, H.2.2.2 i h]

theorem compression {a b : ZMod 333 → ℤ} (H : IsPair a b)
    (π : ZMod 333 →+ D) (m : ℕ)
    (fib : ∀ s, (univ.filter fun i => π i = s).card = m) (s : D) :
    corr (project π a) s + corr (project π b) s =
      (if s = 0 then 668 else 0) - 2*(m:ℤ) :=
  calc
    _ = project π (fun i => corr a i + corr b i) s :=
      (congrArg₂ (· + ·) (project_corr π a s) (project_corr π b s)).trans (proj_add ..).symm
    _ = project π (fun i => if i = 0 then 668 else 0) s +
          project π (fun _ => -2) s :=
      (congrArg (fun f => project π f s) (funext (pair_corr H))).trans (proj_add ..)
    _ = _ := by
      simp [project, ← sum_filter, fib, eq_comm (a := (0:D)), sub_eq_add_neg, mul_comm]


omit [Fintype D] in
theorem project_permute (π : G →+ D) (x : G → ℤ) (σ : Equiv.Perm G) (τ : Equiv.Perm D)
    (comm : ∀ i, π (σ i) = τ (π i)) (fixed : ∀ i, x (σ i) = x i) (s : D) :
    project π x (τ s) = project π x s :=
  (Equiv.sum_comp σ (fun i => if π i = τ s then x i else 0)).symm.trans
    (by simp [project, comm, fixed])

omit [Fintype D] in
theorem project_count (π : G →+ D) (s : D) :
    project π (fun _ => (1 : ℤ)) s =
      ((univ.filter fun i => π i = s).card : ℤ) :=
  by simp [project, ← sum_filter]

theorem fibers (π : G →+ D) (surj : Function.Surjective π) (m : ℕ)
    (size : Fintype.card G = Fintype.card D * m) (s : D) :
    (univ.filter fun i => π i = s).card = m :=
  let f := fun _ : G => (1:ℤ)
  let flat : ∀ t : D, project π f t = project π f 0 := fun t =>
    Exists.elim (surj t) fun u h =>
      (Equiv.sum_comp (Equiv.addRight u) (fun i => if π i = t then f i else 0)).symm.trans
        (by simp [project, f, ← h])
  have scale : (Fintype.card D:ℤ) * project π f 0 = (Fintype.card D:ℤ) * m :=
    calc
      _ = ∑ _ : D, project π f 0 := by simp
      _ = ∑ i, f i := (sum_congr rfl fun t _ => (flat t).symm).trans (project_sum π f)
      _ = _ := by simp [f, size]
  have val : project π f 0 = (m:ℤ) :=
    mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) scale
  Int.ofNat_injective ((project_count π s).symm.trans ((flat s).trans val))

def p111 : ZMod 333 →+ ZMod 111 :=
  (ZMod.castHom (by decide : 111 ∣ 333) (ZMod 111)).toAddMonoidHom

theorem onto111 : Function.Surjective p111 := fun t =>
  ⟨(t.val : ZMod 333), by simp [p111]⟩

theorem exact111 {a b : ZMod 333 → ℤ} (h : IsPair a b) (s : ZMod 111) :
    corr (project p111 a) s + corr (project p111 b) s =
      (if s = 0 then 668 else 0) - 6 :=
  compression h p111 3 (fibers p111 onto111 3 (by simp [ZMod.card])) s

theorem three_sum {x : ZMod 333 → ℤ} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (s : ZMod 111) :
    project p111 x s = -3 ∨ project p111 x s = -1 ∨
    project p111 x s = 1 ∨ project p111 x s = 3 :=
  let S := univ.filter fun i => p111 i = s
  let T := S.filter fun i => x i = 1
  have hS : S.card = 3 := fibers p111 onto111 3 (by simp [ZMod.card]) s
  have hT : T.card ≤ S.card := card_le_card (filter_subset _ _)
  have h : project p111 x s = (T.card:ℤ) * 2 - S.card :=
    calc
      _ = ∑ i ∈ S, x i := (sum_filter ..).symm
      _ = ∑ i ∈ S, ((if x i = 1 then (2:ℤ) else 0) - 1) :=
        sum_congr rfl fun i _ => (hx i).elim (fun e => by simp [e]) (fun e => by simp [e])
      _ = _ := by simp [sum_sub_distrib, ← sum_filter, T]
  by omega

def Relaxation (a b : ZMod 111 → ℤ) : Prop :=
  (∀ x ∈ [a,b], (∑ i, x i) = 1 ∧
    ∀ i, x i = -3 ∨ x i = -1 ∨ x i = 1 ∨ x i = 3) ∧
  ∀ s, corr a s + corr b s = (if s = 0 then 668 else 0) - 6

theorem necessary111 {a b : ZMod 333 → ℤ} (h : IsPair a b) :
    Relaxation (project p111 a) (project p111 b) :=
  ⟨fun _ hx =>
    Or.elim (List.mem_cons.mp hx)
      (fun e => e.symm ▸ show (∑ i, project p111 a i) = 1 ∧ _ from
        ⟨(project_sum ..).trans h.2.1, three_sum (fun i => (h.1 i).1)⟩)
      (fun e => (List.mem_singleton.mp e).symm ▸ show (∑ i, project p111 b i) = 1 ∧ _ from
        ⟨(project_sum ..).trans h.2.2.1, three_sum (fun i => (h.1 i).2)⟩),
   exact111 h⟩

def center (x : ZMod 333 → ℤ) : ZMod 333 := ∑ i, i * (x i : ZMod 333)

theorem fixed_center (x : ZMod 333 → ℤ) (mass : (∑ i, x i) = 1)
    (σ : Equiv.Perm (ZMod 333)) (u d : ZMod 333)
    (aff : ∀ i, σ i = u*i+d) (inv : ∀ i, x (σ i) = x i) :
    center x = u * center x + d :=
  calc
    _ = ∑ i, σ i * (x (σ i) : ZMod 333) := (Equiv.sum_comp σ (fun i => i * (x i : ZMod 333))).symm
    _ = ∑ i, (u*i+d) * (x i : ZMod 333) :=
      sum_congr rfl fun i _ => by rw [inv i, aff i]
    _ = u * center x + d * ((∑ i, x i : ℤ) : ZMod 333) :=
      by simp [center, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ = _ := by simp [mass]

/-- Recentering removes all affine translation parts simultaneously. -/
theorem centered (x : ZMod 333 → ℤ) (mass : (∑ i, x i) = 1)
    (σ : Equiv.Perm (ZMod 333)) (u d : ZMod 333)
    (aff : ∀ i, σ i = u*i+d) (inv : ∀ i, x (σ i) = x i) (i : ZMod 333) :
    x (u * i + center x) = x (i + center x) :=
  have h : u * i + center x = σ (i + center x) :=
    calc
      _ = u * i + (u * center x + d) := congrArg (u * i + ·) (fixed_center x mass σ u d aff inv)
      _ = _ := by rw [aff, mul_add, add_assoc]
  (congrArg x h).trans (inv _)

def Gap (z : ℤ) : Prop :=
  (-3 ≤ z ∧ z ≤ 3 ∧ z*z ≤ 9) ∨ ((z ≤ -15 ∨ 15 ≤ z) ∧ 225 ≤ z*z)

theorem congruence_gap (v c : ℤ) (lc : -3 ≤ c) (uc : c ≤ 3)
    (q : ℤ) (e : v = c + 18*q) :
    Gap v :=
  if h : -3 ≤ v ∧ v ≤ 3 then
    .inl ⟨h.1, h.2, by nlinarith [mul_nonneg (show 0 ≤ 3-v by omega) (show 0 ≤ 3+v by omega)]⟩
  else
    have k : v ≤ -15 ∨ 15 ≤ v := by omega
    .inr ⟨k, k.elim
      (fun hv => by nlinarith [mul_self_nonneg (v+15)])
      (fun hv => by nlinarith [mul_self_nonneg (v-15)])⟩

theorem gap_triple {a b c : ℤ}
    (ha : Gap a) (hb : Gap b) (hc : Gap c) (h : a+b+c = 1)
    (e : a*a+b*b+c*c ≤ 446) : a*a+b*b+c*c ≤ 27 := by
  have ha0 := mul_self_nonneg a
  have hb0 := mul_self_nonneg b
  have hc0 := mul_self_nonneg c
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

theorem gap_impossible {a b c d e f : ℤ}
    (ha : Gap a) (hb : Gap b) (hc : Gap c) (hd : Gap d) (he : Gap e) (hf : Gap f)
    (h₁ : a+b+c = 1) (h₂ : d+e+f = 1)
    (n : a*a+b*b+c*c+(d*d+e*e+f*f) = 446) : False :=
  have l := gap_triple ha hb hc h₁
    (by linarith [mul_self_nonneg d, mul_self_nonneg e, mul_self_nonneg f])
  have r := gap_triple hd he hf h₂
    (by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c])
  by omega

def modThree : ZMod 111 →+ ZMod 3 :=
  (ZMod.castHom (by decide : 3 ∣ 111) (ZMod 3)).toAddMonoidHom

theorem ontoThree : Function.Surjective modThree := fun t =>
  ⟨(t.val : ZMod 111), by simp [modThree]⟩

abbrev Place := Option (Fin 4 × Fin 9)

/-- The singleton and the four 16-orbits in each residue class mod 3. -/
def index111 (x : ZMod 3 × Place) : ZMod 111 :=
  ↑(37*x.1.val + (match x.2 with
    | none => 0
    | some (i,j) => 3*2^i.val*16^j.val : ℕ))

def labels : List Place :=
  [none, some (2,2), some (3,2), some (0,0), some (0,3), some (1,8), some (1,0), some (2,1), some (1,3), some (2,6), some (2,8), some (0,1), some (2,0), some (1,5), some (3,1), some (3,5), some (2,3), some (1,4), some (3,6), some (1,2), some (3,8), some (0,8), some (1,1), some (1,6), some (3,0), some (0,5), some (2,5), some (0,4), some (0,2), some (3,7), some (0,6), some (3,4), some (3,3), some (2,7), some (2,4), some (1,7), some (0,7)]

def readIndex (x : ZMod 111) : ZMod 3 × Place :=
  (↑x.val, labels.getD (x.val % 37) none)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem read_index : ∀ p, readIndex (index111 p) = p := by decide

noncomputable def coords : (ZMod 3 × Place) ≃ ZMod 111 :=
  Equiv.ofBijective index111
    ((Fintype.bijective_iff_injective_and_card _).mpr
     ⟨Function.LeftInverse.injective read_index, by simp [Place, ZMod.card]⟩)

theorem residue_index : ∀ t u, modThree (index111 (t,u)) = t := by decide

theorem orbit_index : ∀ (t : ZMod 3) (i : Fin 4) (j : Fin 9),
    index111 (t,some (i,j)) = 16^j.val * index111 (t,some (i,0)) := by decide

theorem power_invariance {x : ZMod 111 → ℤ} (h : ∀ i, x (16*i) = x i)
    (i : ZMod 111) (k : ℕ) : x (16^k*i) = x i :=
  Nat.rec (by simp) (fun k ih =>
    (show x (16^(k+1)*i) = x (16 * (16^k*i)) by rw [pow_succ', mul_assoc]).trans
      ((h _).trans ih)) k

theorem fiber_shape (x : ZMod 111 → ℤ) (h : ∀ i, x (16*i) = x i) (s : ZMod 3) :
    project modThree x s = x (index111 (s,none)) +
      9 * ∑ i : Fin 4, x (index111 (s,some (i,0))) :=
  calc
    _ = ∑ t : ZMod 3, ∑ u : Place, if t = s then x (index111 (t,u)) else 0 :=
      (Equiv.sum_comp coords (fun i => if modThree i = s then x i else 0)).symm.trans
        ((Fintype.sum_prod_type _).trans (by simp [coords, residue_index]))
    _ = ∑ u : Place, x (index111 (s,u)) :=
      sum_comm.trans (by simp)
    _ = _ := (Fintype.sum_option _).trans
      (congrArg (x (index111 (s,none)) + ·) ((Fintype.sum_prod_type _).trans
        (calc
          _ = ∑ i : Fin 4, ∑ _ : Fin 9, x (index111 (s,some (i,0))) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
              (congrArg x (orbit_index s i j)).trans (power_invariance h _ j.val)
          _ = _ := by simp [mul_sum])))

def Sign3 (n : ℤ) : Prop := n = -3 ∨ n = -1 ∨ n = 1 ∨ n = 3

theorem orbit_gap (x : ZMod 111 → ℤ) (hx : ∀ i, Sign3 (x i))
    (h : ∀ i, x (16*i) = x i) (s : ZMod 3) : Gap (project modThree x s) :=
  let z := x (index111 (s,none))
  let y := fun i : Fin 4 => x (index111 (s,some (i,0)))
  have hz : Sign3 z := hx _
  have hy : ∀ i, Sign3 (y i) := fun _ => hx _
  have en : ∑ i, y i = y 0 + y 1 + y 2 + y 3 := by
    simp [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide, add_assoc]
  have eq : project modThree x s = z+9*(y 0+y 1+y 2+y 3) :=
    (fiber_shape x h s).trans (by rw [← en])
  have odd : ∀ i, y i % 2 = 1 := fun j =>
    have hj : y j = -3 ∨ y j = -1 ∨ y j = 1 ∨ y j = 3 := hy j
    by omega
  have hz' : z = -3 ∨ z = -1 ∨ z = 1 ∨ z = 3 := hz
  have o0 := odd 0
  have o1 := odd 1
  have o2 := odd 2
  have o3 := odd 3
  congruence_gap _ z (by omega) (by omega) ((y 0+y 1+y 2+y 3)/2) (by omega)

theorem sum3 (x : ZMod 3 → ℤ) : (∑ i, x i) = x 0 + x 1 + x 2 :=
  by simp [show (univ : Finset (ZMod 3)) = {0,1,2} by decide, show (0:ZMod 3) ≠ 2 by decide,
           show (1:ZMod 3) ≠ 2 by decide, add_assoc]

theorem relEnergy {A B : ZMod 111 → ℤ} (h : Relaxation A B) :
    corr (project modThree A) 0 + corr (project modThree B) 0 = 446 :=
  have fib := fibers modThree ontoThree 37 (by simp [ZMod.card])
  calc
    _ = project modThree (fun i => corr A i + corr B i) 0 :=
      (congrArg₂ (· + ·) (project_corr ..) (project_corr ..)).trans (proj_add ..).symm
    _ = project modThree (fun i => if i = 0 then 668 else 0) 0 +
          project modThree (fun _ => -6) 0 :=
      (congrArg (fun f => project modThree f 0) (funext h.2)).trans (proj_add ..)
    _ = _ := by simp [project, ← sum_filter, fib]

theorem energy3 (x : ZMod 3 → ℤ) :
    corr x 0 = x 0*x 0 + x 1*x 1 + x 2*x 2 :=
  (sum3 (fun i => x i * x (i+0))).trans (by simp)

theorem noCommon16 {A B : ZMod 111 → ℤ} (h : Relaxation A B)
    (ha : ∀ i, A (16*i) = A i) (hb : ∀ i, B (16*i) = B i) : False :=
  have a := h.1 A (by simp)
  have b := h.1 B (by simp)
  have ga := orbit_gap A a.2 ha
  have gb := orbit_gap B b.2 hb
  gap_impossible (ga 0) (ga 1) (ga 2) (gb 0) (gb 1) (gb 2)
    ((sum3 _).symm.trans ((project_sum ..).trans a.1))
    ((sum3 _).symm.trans ((project_sum ..).trans b.1))
    ((congrArg₂ (· + ·) (energy3 _).symm (energy3 _).symm).trans (relEnergy h))

def perm333 : Equiv.Perm (ZMod 333) where
  toFun x := 127*x
  invFun x := 118*x
  left_inv x := by simp only [← mul_assoc, show (118:ZMod 333)*127 = 1 by decide, one_mul]
  right_inv x := by simp only [← mul_assoc, show (127:ZMod 333)*118 = 1 by decide, one_mul]

def perm111 : Equiv.Perm (ZMod 111) where
  toFun x := 16*x
  invFun x := 7*x
  left_inv x := by simp only [← mul_assoc, show (7:ZMod 111)*16 = 1 by decide, one_mul]
  right_inv x := by simp only [← mul_assoc, show (16:ZMod 111)*7 = 1 by decide, one_mul]

theorem commutes (i : ZMod 333) : p111 (perm333 i) = perm111 (p111 i) :=
  show (ZMod.castHom (by decide : 111 ∣ 333) (ZMod 111)) (127*i) = 16 * p111 i from
  (map_mul _ _ _).trans (congrArg (· * p111 i) (by decide : p111 127 = 16))

theorem noCommon127 {a b : ZMod 333 → ℤ} (h : IsPair a b)
    (ha : ∀ i, a (127*i) = a i) (hb : ∀ i, b (127*i) = b i) : False :=
  noCommon16 (necessary111 h)
    (project_permute p111 a perm333 perm111 commutes ha)
    (project_permute p111 b perm333 perm111 commutes hb)

end Legendre
