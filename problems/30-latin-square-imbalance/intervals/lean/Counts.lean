import Packets

/-!
# Balancing the counts of pairs and triples

The number of triples per row on a class has the parity of its size.
A cyclic allocation of the two-unit increments keeps the column totals
and the row totals exact.
-/

namespace Balance.Groups
open Finset
variable {n P T : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma floor_sum (hn : 0 < n) (r : ℕ) :
    ∑ i : Fin n, (r+i.val)/n = r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (r+i)/n)]
  induction r with
  | zero =>
    simp only [zero_add]
    exact sum_eq_zero fun i hi => Nat.div_eq_of_lt (mem_range.mp hi)
  | succ r ih =>
    have e := (sum_range_succ (fun i => (r+i)/n) n).symm.trans
      (sum_range_succ' (fun i => (r+i)/n) n)
    simp only [Nat.add_div_right _ hn, Nat.add_zero, ih] at e
    simp_rw [show ∀ i, r.succ + i = r + (i+1) from fun i => by omega]
    omega

omit [Fintype ι] in
lemma increments (hn : 0 < n) (r : ι → ℕ) (s : Finset ι) (hr : ∀ j, r j ≤ n) :
    ∃ z : Fin n → ι → ℕ, (∀ i, ∀ j ∈ s, z i j ≤ 1) ∧
      (∀ j ∈ s, ∑ i, z i j = r j) ∧
      ∀ i, ∑ j ∈ s, z i j = ((∑ j ∈ s, r j) + i.val)/n := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, by simp,by simp, fun i => ?_⟩
    simp [Nat.div_eq_of_lt i.isLt]
  | @insert a s ha ih =>
    obtain ⟨z,hz,hc,hw⟩ := ih
    let R := ∑ j ∈ s, r j
    let y (i : Fin n) := (r a + R + i.val)/n - (R+i.val)/n
    have low (i : Fin n) : (R+i.val)/n ≤ (r a + R + i.val)/n :=
      Nat.div_le_div_right (by omega)
    have h (i) : y i + (R+i.val)/n = (r a + R + i.val)/n := Nat.sub_add_cancel (low i)
    have hi (i : Fin n) : y i ≤ 1 := by
      have high : (r a + R + i.val)/n ≤ (R+i.val+n)/n :=
        Nat.div_le_div_right (by have := hr a; omega)
      rw [Nat.add_div_right _ hn] at high
      unfold y; omega
    have sy : ∑ i, y i = r a := by
      have hh := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => h i)
      rw [sum_add_distrib, floor_sum hn, floor_sum hn] at hh
      omega
    let f (i) (j) := if j = a then y i else z i j
    have fs (i j) (hj : j ∈ s) : f i j = z i j := by
      have hne : j ≠ a := by rintro rfl; exact ha hj
      exact if_neg hne
    refine ⟨f,?_,?_,?_⟩
    · intro i j hj
      rcases mem_insert.mp hj with eq|mem
      · subst j; simpa [f] using hi i
      · rw [fs i j mem]; exact hz i j mem
    · intro j hj
      rcases mem_insert.mp hj with eq|mem
      · subst j; simpa [f] using sy
      · exact (sum_congr rfl (fun i _ => fs i j mem)).trans (hc j mem)
    · intro i
      rw [sum_insert ha, sum_insert ha, sum_congr rfl (fs i), hw]
      simpa only [f, if_true, R] using h i

lemma size_sum (c : Fin n → ι) : ∑ j, size c j = n := by
  have hh := sum_fiberwise (univ : Finset (Fin n)) c (fun _ => (1:ℕ))
  simpa [size] using hh

/-- Lower rounded count and number of two-unit increments. -/
lemma round_count (hn : 0 < n) (hp : n ≤ 10*P) (ht : n ≤ 10*T)
    (eq : 2*P + 3*T = n) (ho : n%2=1) (to' : T%2=1)
    (r : ℕ) (hr : 100 ≤ r) :
    ∃ a e : ℕ, e < n ∧ a%2 = r%2 ∧ 3*(a+2) ≤ r ∧ n*a + 2*e = T*r := by
  let q := T*r/n
  have lo : n*q ≤ T*r := Nat.mul_div_le _ _
  have up : T*r < n*(q+1) := by
    have := Nat.mod_add_div (T*r) n
    have := Nat.mod_lt (T*r) hn
    rw [Nat.mul_add,Nat.mul_one]
    unfold q
    omega
  have hT : n ≤ T*r := ht.trans (by nlinarith)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hT)
  let a := if q%2=r%2 then q else q-1
  have ha : a%2=r%2 ∧ a ≤ q ∧ q ≤ a+1 := by unfold a; split <;> omega
  have low := (Nat.mul_le_mul_left n ha.2.1).trans lo
  have high : T*r < n*a+2*n := by
    calc
      _ < n*(q+1) := up
      _ ≤ n*(a+2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have even : (n*a)%2=(T*r)%2 := by
    rw [Nat.mul_mod,Nat.mul_mod T,ho,to',ha.1]
  have fit : 3*(a+2) ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hn
    nlinarith [congrArg (· * r) eq]
  exact ⟨a,(T*r-n*a)/2,by omega,ha.1,fit,by omega⟩

theorem packet_counts (c : Fin n → ι) (hn : 0 < n) (hp : n ≤ 10*P) (ht : n ≤ 10*T)
    (eq : 2*P + 3*T = n) (ho : n%2=1) (hs : ∀ j, 100 ≤ size c j) :
    ∃ x y : Fin n → ι → ℕ, (∀ i, ∑ j, x i j = P) ∧ (∀ i, ∑ j, y i j = T) ∧
      (∀ j, ∑ i, x i j = P * size c j) ∧ (∀ j, ∑ i, y i j = T * size c j) ∧
      ∀ i j, 2*x i j + 3*y i j = size c j := by
  have to' : T%2 = 1 := by omega
  choose a e h using fun j => round_count hn hp ht eq ho to' _ (hs j)
  obtain ⟨z,hz,hc,hrow⟩ := increments hn e univ (fun j => (h j).1.le)
  let y (i : Fin n) (j : ι) := a j + 2*z i j
  let x (i : Fin n) (j : ι) := (size c j - 3*y i j)/2
  have w (i j) : 2*x i j + 3*y i j = size c j := by
    have := hz i j (mem_univ j)
    have := h j
    unfold x y
    omega
  have ty (j) : ∑ i, y i j = T * size c j := by
    simp only [y,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id, hc j (mem_univ _)]
    exact (h j).2.2.2
  have tx (j) : ∑ i, x i j = P * size c j := by
    have hw := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => w i j)
    simp only [sum_add_distrib,← mul_sum,ty,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id] at hw
    nlinarith [congrArg (· * size c j) eq]
  have sum_e := sum_congr (rfl : (univ : Finset ι) = univ) (fun j _ => (h j).2.2.2)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,size_sum] at sum_e
  let A := ∑ j, a j
  have ha : A%2 = T%2 := by
    have hh : (n*A + 2*(∑ j, e j))%2 = (T*n)%2 := congrArg (·%2) sum_e
    rw [Nat.add_mod,Nat.mul_mod n,Nat.mul_mod 2,Nat.mul_mod T, ho] at hh
    omega
  have hle : A ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [mul_comm n T]
    exact (Nat.le_add_right _ _).trans sum_e.le
  let u := (T-A)/2
  have hu : 2*u + A = T := by unfold u; omega
  have hsum : ∑ j, e j = n*u := by
    change n*A + 2*(∑ j, e j) = T*n at sum_e
    nlinarith [congrArg (· * n) hu]
  have ry (i) : ∑ j, y i j = T := by
    simp only [y,sum_add_distrib,← mul_sum,hrow,hsum]
    rw [add_comm (n*u),Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt]
    change A + _ = T
    omega
  have rx (i) : ∑ j, x i j = P := by
    have hh := sum_congr (rfl : (univ : Finset ι) = univ) (fun j _ => w i j)
    rw [sum_add_distrib,← mul_sum,← mul_sum,ry,size_sum] at hh
    omega
  exact ⟨x,y,rx,ry,tx,ty,w⟩

end Balance.Groups
