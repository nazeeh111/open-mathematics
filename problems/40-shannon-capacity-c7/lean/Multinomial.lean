import Pool

/-!
Exact cancellation when refining groups and finite type estimates with
all denominators cleared. The code works with lists of natural counts,
including empty lists and zero entries.
-/
namespace C7.Pool
set_option maxHeartbeats 3000000

def multi : List Nat → Nat
  | [] => 1
  | i::t => bin i t.sum * multi t

def facts (l : List Nat) := (l.map fac).prod

theorem facts_pos (l : List Nat) : 0 < facts l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih => simpa [facts] using Nat.mul_pos (fac_pos x) ih

theorem multi_fac (l : List Nat) : multi l * facts l = fac l.sum := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [multi,show facts (i::t) = fac i * facts t by simp [facts],
        List.sum_cons,← bin_fac i t.sum,← ih]
    ac_rfl

def sizes (u : List (List Nat)) := u.map List.sum

theorem sizes_sum (u : List (List Nat)) : u.flatten.sum = (sizes u).sum := by
  induction u with
  | nil => rfl
  | cons t l ih => simp only [List.flatten_cons,List.sum_append,ih,
                          sizes,List.map_cons,List.sum_cons]

theorem cancel_groups (u : List (List Nat)) :
    (u.map multi).prod * facts u.flatten = facts (sizes u) := by
  induction u with
  | nil => rfl
  | cons t l ih =>
    have f : facts (t++l.flatten) = facts t * facts l.flatten := by
      simp [facts]
    have s : facts (sizes (t::l)) = fac t.sum * facts (sizes l) := by
      simp [facts,sizes]
    rw [List.map_cons,List.prod_cons,List.flatten_cons,f,s,← multi_fac t,← ih]
    ac_rfl

private theorem cancel {z x y : Nat} (pos : 0 < z) (h : x*z = y*z) : x = y :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h) pos)
                 (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h.symm) pos)

/-- Refine each coarse class into any list of subclasses. -/
theorem collapse (u : List (List Nat)) :
    multi (sizes u) * (u.map multi).prod = multi u.flatten := by
  apply cancel (facts_pos u.flatten)
  rw [Nat.mul_assoc,cancel_groups,multi_fac,multi_fac,sizes_sum]

/-- Mode comparison for one factor of a multinomial probability. -/
theorem ratio (a i : Nat) : a^i * fac a ≤ a^a * fac i := by
  rcases Nat.le_total a i with ai|ia
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ai
    clear ai
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [← Nat.add_assoc,fac_succ,Nat.pow_succ]
      calc
        _ = a * (a^(a+k) * fac a) := by ac_rfl
        _ ≤ (a+k+1) * (a^a * fac (a+k)) :=
          Nat.mul_le_mul (by omega) ih
        _ = _ := by ac_rfl
  · have bound (k : Nat) (e : i+k ≤ a) : fac (i+k) ≤ a^k * fac i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc,fac_succ,Nat.pow_succ,Nat.mul_comm (a^k) a,
            Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (ih (by omega))
    have z := bound (a-i) (by omega)
    rw [Nat.add_sub_of_le ia] at z
    apply Nat.le_trans (Nat.mul_le_mul_left (a^i) z)
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le ia]
    exact Nat.le_refl _

def term (a b i j : Nat) := bin i j * (a^i*b^j)

theorem mode (a b i j : Nat) (e : i+j = a+b) :
    term a b i j ≤ term a b a b := by
  apply Nat.le_of_mul_le_mul_right (c := (fac a * fac b)*(fac i * fac j)) _
    (Nat.mul_pos (Nat.mul_pos (fac_pos _) (fac_pos _)) (Nat.mul_pos (fac_pos _) (fac_pos _)))
  unfold term
  calc
    _ = bin i j * (fac i * fac j) * (a^i * fac a * (b^j * fac b)) := by ac_rfl
    _ ≤ bin a b * (fac a * fac b) * (a^a * fac i * (b^b * fac j)) := by
      rw [bin_fac,bin_fac,e]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (ratio a i) (ratio b j))
    _ = _ := by ac_rfl

def diagonal : Nat → (Nat → Nat → Nat) → Nat
  | 0, f => f 0 0
  | n+1, f => f 0 (n+1) + diagonal n (fun i j => f (i+1) j)

theorem last (n : Nat) (f : Nat → Nat → Nat) :
    diagonal (n+1) f = diagonal n (fun i j => f i (j+1)) + f (n+1) 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [diagonal,ih]
    conv => rhs; rw [diagonal]
    exact (Nat.add_assoc _ _ _).symm

theorem linear (n a b : Nat) (f g h : Nat → Nat → Nat)
    (e : ∀ i j, i+j=n → f i j = a * g i j + b * h i j) :
    diagonal n f = a * diagonal n g + b * diagonal n h := by
  induction n generalizing f g h with
  | zero => exact e 0 0 rfl
  | succ n ih =>
    simp only [diagonal]
    rw [e 0 (n+1) (by omega),
      ih _ (fun i j => g (i+1) j) (fun i j => h (i+1) j) (fun i j eq => e (i+1) j (by omega)),
      Nat.mul_add,Nat.mul_add b]
    ac_rfl

def down (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, j => f i j

private theorem bin_zero (k : Nat) : bin k 0 = 1 := by cases k <;> simp [bin]

theorem expand (a b n : Nat) : diagonal n (term a b) = (a+b)^n := by
  induction n with
  | zero => simp [diagonal,term,bin]
  | succ n ih =>
    let f := term a b
    let g := down f
    let h := fun i j => down (fun r s => f s r) j i
    have e : ∀ i j, i+j=n+1 → f i j = a * g i j + b * h i j := by
      intro i j eq
      cases i <;> cases j
      · omega
      · simp [f,g,h,down,term,bin,Nat.pow_succ,Nat.mul_comm]
      · simp [f,g,h,down,term,bin_zero,Nat.pow_succ,Nat.mul_comm]
      · simp only [f,g,h,down,term,bin_step,Nat.add_mul,Nat.pow_succ]
        congr 1 <;> ac_rfl
    have gx : diagonal (n+1) g = diagonal n f := by
      rw [diagonal]; exact Nat.zero_add _
    have hx : diagonal (n+1) h = diagonal n f := by
      rw [last]; exact Nat.add_zero _
    rw [linear _ a b f g h e,gx,hx,show diagonal n f = (a+b)^n from ih,
        ← Nat.add_mul,Nat.mul_comm,Nat.pow_succ]



theorem max_le_total (n : Nat) (f : Nat → Nat → Nat)
    (i j : Nat) (e : i+j=n) : f i j ≤ diagonal n f := by
  induction n generalizing f i j with
  | zero =>
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact Nat.le_refl _
  | succ n ih =>
    rw [diagonal]
    cases i with
    | zero =>
      rw [show j = n+1 by omega]
      exact Nat.le_add_right _ _
    | succ i =>
      exact Nat.le_trans (ih (fun u v => f (u+1) v) i j (by omega)) (Nat.le_add_left _ _)

theorem total_le_max (n : Nat) (f : Nat → Nat → Nat) (w : Nat)
    (h : ∀ i j, i+j=n → f i j ≤ w) : diagonal n f ≤ (n+1)*w := by
  induction n generalizing f with
  | zero => simpa [diagonal] using h 0 0 rfl
  | succ n ih =>
    rw [diagonal,Nat.succ_mul (n+1),Nat.add_comm _ w]
    exact Nat.add_le_add (h 0 (n+1) (by omega))
      (ih (fun i j => f (i+1) j) (fun i j eq => h (i+1) j (by omega)))

theorem binomial (a b : Nat) :
    term a b a b ≤ (a+b)^(a+b) ∧ (a+b)^(a+b) ≤ (a+b+1)*term a b a b := by
  rw [← expand]
  exact ⟨max_le_total _ _ _ _ rfl,total_le_max _ _ _ (mode a b)⟩

def own (l : List Nat) := (l.map fun n => n^n).prod

/-- The two bounds after clearing powers of the common sample size.
A class of size zero contributes 0^0 = 1. -/
theorem multinomial (l : List Nat) :
    multi l * own l ≤ l.sum^l.sum ∧
    l.sum^l.sum ≤ (l.sum+1)^l.length * (multi l * own l) := by
  induction l with
  | nil => simp [own,multi]
  | cons a t ih =>
    have p : own (a::t) = a^a * own t := by simp [own]
    have e : multi (a::t) * own (a::t) = bin a t.sum * a^a * (multi t * own t) := by
      rw [multi,p]
      ac_rfl
    obtain ⟨lo,hi⟩ := binomial a t.sum
    rw [List.sum_cons,List.length_cons,e]
    constructor
    · apply Nat.le_trans _ lo
      unfold term
      rw [← Nat.mul_assoc (bin a t.sum) (a^a)]
      exact Nat.mul_le_mul_left _ ih.1
    · apply Nat.le_trans hi
      have z : t.sum^t.sum ≤ (a+t.sum+1)^t.length * (multi t * own t) :=
        Nat.le_trans ih.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      unfold term
      rw [Nat.pow_succ (a+t.sum+1)]
      calc
        _ ≤ (a+t.sum+1) * (bin a t.sum * (a^a * ((a+t.sum+1)^t.length * (multi t*own t)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z))
        _ = _ := by ac_rfl

#print axioms C7.Pool.collapse
#print axioms C7.Pool.mode
#print axioms C7.Pool.expand
#print axioms C7.Pool.multinomial

end C7.Pool
