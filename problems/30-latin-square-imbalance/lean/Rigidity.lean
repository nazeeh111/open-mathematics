import HalfCuts

/-!
# Coincident halves and the graph of larger distances

No cyclicity hypothesis is imposed. The two extremal sign profiles
consume the available cut energy. The argument uses the full rank
table in both directions and all weighted sums are integral.
-/

namespace Balance.Frame
open Finset
variable {n m : ℕ} (P : Layout n)

/-- A sign on the rows for the positions of one symbol. -/
def mark (m : ℕ) (s : Fin n) : Vec n := half m (coords P s)

lemma cut_total {x : Vec n} (hx : ∑ i, x i = 0) (j : ℕ) (hj : j ≤ n) :
    ∑ u, ps (coords P u) x j = 0 := by
  unfold ps
  rw [sum_comm]
  have e (i : Fin n) :
      ∑ u, (if (coords P u i).val < j then x i else 0) = (j:ℤ)*x i := by
    conv_rhs => lhs; rw [← before_card (P.pos i).bijective j hj]
    simp only [coords, sum_mul, ite_mul, one_mul, zero_mul]
  simp_rw [e]
  rw [← mul_sum, hx, mul_zero]

private lemma eligible {n : ℕ} (hn : n % 3 = 1) :
    6*((low n + degree2 n)*(n:ℤ)-(n:ℤ)*n) =
      2*((n:ℤ)*((n:ℤ)^2+2)-6*n) := by
  have h : 3*degree2 n=2*((n:ℤ)-1) := by unfold degree2; omega
  have w := (low_arith hn).1
  linarith [congrArg (fun x => x*(n:ℤ)) w, congrArg (fun x => x*(n:ℤ)) h]

theorem tight {s t : Fin n} (hn : n % 3 = 1) (hw : P.window)
    (hm : n = 2*m) (hst : s ≠ t)
    (h : mark P m t = mark P m s ∨ mark P m t = -mark P m s) :
    (∑ u, form (coords P u) (mark P m s) (mark P m s)) =
       (low n + degree2 n)*(n:ℤ) ∧
    ∀ u, u ≠ s → u ≠ t → ∀ j : ℕ, j ≤ n → j%2 = 0 →
      ps (coords P u) (mark P m s) j = 0 := by
  let x := mark P m s
  have hx : ∑ i, x i = 0 := center_half (P.col s) hm
  have hs : ∀ i, x i = 1 ∨ x i = -1 := signs m (coords P s)
  let y := fun u => form (coords P u) x x
  let z := fun u => y u - (n:ℤ)
  have pos (i : Fin n) : 0 ≤ z i :=
    sub_nonneg.mpr (sign_energy (P.col i) hm hx hs).1
  have es : 6*y s = (n:ℤ)*((n:ℤ)^2+2) := aligned_energy (P.col s) hm
  have et : 6*y t = (n:ℤ)*((n:ℤ)^2+2) := by
    have e : 6*form (coords P t) (mark P m t) (mark P m t) = _ :=
      aligned_energy (P.col t) hm
    rcases h with h|h
    · rw [h] at e; exact e
    · rw [h, energy_neg] at e; exact e
  have eq : z s + z t = (low n + degree2 n)*(n:ℤ)-(n:ℤ)*n := by
    unfold z
    linarith [eligible hn]
  have sub := sum_le_sum_of_subset_of_nonneg
    (show ({s,t} : Finset (Fin n)) ⊆ univ from subset_univ _)
    (fun b _ _ => pos b)
  have st : s ∉ ({t} : Finset (Fin n)) := by simp [hst]
  rw [sum_insert st, sum_singleton, eq] at sub
  have ht : ∑ u, z u = (∑ u, y u) - (n:ℤ)*n := by
    simp [z,sum_sub_distrib]
  have up : ∑ u, y u ≤ (low n + degree2 n)*(n:ℤ) := by
    have e := frame_bound P hn hw x hx
    rw [norm_sign hs] at e
    exact e
  have total : ∑ u, y u = (low n + degree2 n)*(n:ℤ) := by linarith
  refine ⟨total, ?_⟩
  intro u hus hut
  have sub' := sum_le_sum_of_subset_of_nonneg
    (show ({u,s,t} : Finset (Fin n)) ⊆ univ from subset_univ _)
    (fun b _ _ => pos b)
  rw [sum_insert (by simp [hus,hut] : u ∉ ({s,t} : Finset (Fin n))),
    sum_insert st, sum_singleton, eq] at sub'
  have zero : z u = 0 := by linarith [pos u]
  exact (sign_energy (P.col u) hm hx hs).2 (sub_eq_zero.mp zero)

/-- Distinct symbols cannot occupy the same half in all rows. -/
theorem distinct_halves (hn : n % 3 = 1) (hw : P.window) (hm : n = 2*m)
    (h4 : 4 < n) : Function.Injective (mark P m) := by
  intro s t he
  by_contra hst
  let x := mark P m s
  have hx : ∑ i, x i = 0 := center_half (P.col s) hm
  have vanish := (tight P hn hw hm hst (Or.inl he.symm)).2
  have e (u : Fin n) : ps (coords P u) x 2 =
      (if u = s then (2:ℤ) else 0) + (if u = t then 2 else 0) := by
    by_cases hu : u = s
    · subst u
      rw [if_pos rfl, if_neg hst]
      unfold x mark
      rw [ps_half (f := coords P s) (j := 2) (P.col s) hm (by omega), if_pos (by omega)]
      norm_num
    rw [if_neg hu]
    by_cases hv : u = t
    · subst u
      rw [if_pos rfl]
      unfold x
      rw [he]
      unfold mark
      rw [ps_half (f := coords P t) (j := 2) (P.col t) hm (by omega), if_pos (by omega)]
      norm_num
    rw [if_neg hv]
    exact vanish u hu hv 2 (by omega) (by decide)
  have z := cut_total P hx 2 (by omega)
  simp [e, sum_add_distrib] at z

private theorem high_cross {x : Vec n} (hn : n % 3 = 1) (hw : P.window)
    (hx : ∑ i, x i = 0) (hs : ∀ i, x i = 1 ∨ x i = -1)
    (he : (∑ u, form (coords P u) x x) = (low n + degree2 n)*(n:ℤ))
    {i j : Fin n} (hij : i ≠ j) (hij' : P.D i j = low n + 2) :
    x i = -x j := by
  let loss := fun i j => extra P i j * (1+x i*x j)
  have nonneg (i j : Fin n) : 0 ≤ loss i j := by
    apply mul_nonneg (extra_nonneg P hw i j)
    rcases hs i with e|e <;> rcases hs j with g|g <;> norm_num [e,g]
  have id (i j : Fin n) : -(P.D i j)*x i*x j =
      ((-low n*x i)*x j + (if i=j then low n else 0)) + extra P i j - loss i j := by
    unfold loss extra
    by_cases h : i=j
    · subst j
      rcases hs i with e|e <;> simp [e]
    · rw [if_neg h]
      ring
  rw [all_forms] at he
  simp_rw [id] at he
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hx, mul_zero, sum_const_zero,
    sum_ite_eq, mem_univ, if_true, extra_total P hn, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  have zero : ∑ i, ∑ j, loss i j = 0 := by linarith
  have zeroi := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
    fun j _ => nonneg i j)).mp zero i (mem_univ _)
  have zij := (sum_eq_zero_iff_of_nonneg
    (fun j _ => nonneg i j)).mp zeroi j (mem_univ _)
  unfold loss extra at zij
  rw [if_neg hij, hij'] at zij
  rcases hs i with e|e <;> rcases hs j with g|g <;> simp [e,g] at zij ⊢

theorem crossing {s t : Fin n} (hn : n % 3 = 1) (hw : P.window)
    (hm : n = 2*m) (hst : s ≠ t) (h : mark P m t = -mark P m s)
    {i j : Fin n} (hij : i ≠ j) (hij' : P.D i j = low n + 2) :
    mark P m s i = -mark P m s j :=
  high_cross P hn hw (center_half (P.col s) hm) (signs m (coords P s))
    (tight P hn hw hm hst (Or.inr h)).1 hij hij'

/-- There is at most one unordered pair occupying opposite halves. -/
theorem unique_opposites {s t u v : Fin n} (hn : n % 3 = 1) (hw : P.window)
    (hm : n = 2*m) (h4 : 4 < n) (hst : s ≠ t) (huv : u ≠ v)
    (h : mark P m t = -mark P m s) (k : mark P m v = -mark P m u) :
    (s = u ∧ t = v) ∨ (s = v ∧ t = u) := by
  let x := mark P m s
  let y := mark P m u
  let N := fun i => univ.filter (fun j => j ≠ i ∧ P.D i j = low n+2)
  have c1 (i j : Fin n) (hj : j ∈ N i) : x i = -x j :=
    crossing P hn hw hm hst h (mem_filter.mp hj).2.1.symm (mem_filter.mp hj).2.2
  have c2 (i j : Fin n) (hj : j ∈ N i) : y i = -y j :=
    crossing P hn hw hm huv k (mem_filter.mp hj).2.1.symm (mem_filter.mp hj).2.2
  have xn (i : Fin n) : x i = 1 ∨ x i = -1 := signs m _ i
  have yn (i : Fin n) : y i = 1 ∨ y i = -1 := signs m _ i
  have size (i : Fin n) : #{j | x j = -x i} = m := by
    have w (j : Fin n) : 2*(if x j = -x i then (1:ℤ) else 0) = 1 - x i*x j := by
      rcases xn i with e|e <;> rcases xn j with g|g <;> norm_num [e,g]
    have hx : ∑ j, x j = 0 := center_half (P.col s) hm
    have a := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => w j)
    simp only [← mul_sum, sum_boole, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hx, mul_zero, sub_zero] at a
    omega
  have same (i j : Fin n) (he : x i = x j) : y i = y j := by
    have sub : N i ∪ N j ⊆ univ.filter (fun l => x l = -x i) := by
      intro l hl
      refine mem_filter.mpr ⟨mem_univ l, ?_⟩
      rcases mem_union.mp hl with hl|hl
      · rw [c1 i l hl, neg_neg]
      · rw [he, c1 j l hl, neg_neg]
    have up := card_le_card sub
    rw [size] at up
    have d1 : 3 * #(N i) = n-1 := P.long_degree hn hw i
    have d2 : 3 * #(N j) = n-1 := P.long_degree hn hw j
    have count := card_union_add_card_inter (N i) (N j)
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < #(N i ∩ N j) by omega)
    exact (c2 i l (mem_inter.mp hl).1).trans (c2 j l (mem_inter.mp hl).2).symm
  let i : Fin n := ⟨0,by omega⟩
  have d : 3 * #(N i) = n-1 := P.long_degree hn hw i
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(N i) by omega)
  have halves (l : Fin n) : (x l = x i ∧ y l = y i) ∨ (x l = x j ∧ y l = y j) := by
    by_cases e : x l = x i
    · exact Or.inl ⟨e, same l i e⟩
    · have e' : x l = x j := by
        have := c1 i j hj
        rcases xn l with h|h <;> rcases xn i with g|g <;> omega
      exact Or.inr ⟨e',same l j e'⟩
  have inj := distinct_halves P hn hw hm h4
  by_cases e : x i = y i
  · have eq : mark P m s = mark P m u := by
      funext l
      change x l = y l
      rcases halves l with ⟨hl,gl⟩|⟨hl,gl⟩ <;> linarith [c1 i j hj, c2 i j hj]
    exact Or.inl ⟨inj eq, inj (by rw [h,k,eq])⟩
  · have opp : x i = -y i := by
      rcases xn i with g|g <;> rcases yn i with f|f <;> omega
    have eq : mark P m s = -mark P m u := by
      funext l
      change x l = -y l
      rcases halves l with ⟨hl,gl⟩|⟨hl,gl⟩ <;> linarith [c1 i j hj, c2 i j hj]
    exact Or.inr ⟨inj (by rw [eq,k]), inj (by rw [h,eq,neg_neg])⟩

end Balance.Frame
