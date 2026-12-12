import Growth

/-! # One inserted rank in arbitrary position

The hypothesis below asks only for the old cells used in the
comparison. One rank is inserted in the ordered list and the
exceptions in each old column may use that rank. The old ranks
of the exceptions are distinct across columns.
-/
namespace Balance.Growth
open Frame Finset Restrict
variable {n d m : ℕ}

def insertion (z : Fin (n+1)) (k : Fin n) : Fin (n+1) :=
  ⟨if k.val < z.val then k.val else k.val+1, by split <;> omega⟩

private def spliceLevel (z : Fin (n+1)) (k : Fin n) : Fin (n+1) :=
  if k.val+1 = n then Fin.last n else insertion z k

private lemma value (z : Fin (n+1)) (k : Fin n) :
    (spliceLevel z k).val =
      if k.val+1 = n then n else if k.val < z.val then k.val else k.val+1 := by
  by_cases h : k.val + 1 = n <;> simp [spliceLevel, insertion, h]

private lemma splice_mono (z : Fin (n+1)) : StrictMono (spliceLevel z) := by
  intro i j h
  change i.val < j.val at h
  rw [Fin.lt_def, value, value]
  split_ifs <;> omega

def spliceMatch (a : Fin d ↪ Fin n) (b : Fin d ↪ Fin (n+1))
    (c : Fin n ↪ Fin (n+1)) (z : Fin (n+1)) : Match n (n+1) d :=
  ⟨a,b,c,fun _ => ⟨spliceLevel z, (splice_mono z).injective⟩,fun _ _ => false⟩

def Splice (P : Layout n) (Q : Layout (n+1))
    (a : Fin d ↪ Fin n) (b : Fin d ↪ Fin (n+1)) (c : Fin n ↪ Fin (n+1))
    (z : Fin (n+1)) (u : Equiv.Perm (Fin n)) : Prop :=
  ∀ s i, Q.pos (b i) (c s) = insertion z (P.pos (a i) s) ∨
    (P.pos (a i) s = u s ∧ Q.pos (b i) (c s) = z)

private lemma strip (x k : Fin n) (y z : Fin (n+1)) (r h : Fin n)
    (hh : h.val = min z.val (n-1)) (he : y = insertion z x ∨ (x = r ∧ y = z)) :
    |(if k < x then (1:ℤ) else 0) - (if spliceLevel z k < y then 1 else 0)| ≤
      if x = r then (left id k r + left id k h - 2*(left id k r*left id k h)) else 0 := by
  have agree : spliceLevel z k < insertion z x ↔ k < x := by
    simp only [Fin.lt_def, value, insertion]
    split_ifs <;> omega
  have move : spliceLevel z k < z ↔ k < h := by
    simp only [Fin.lt_def, value]
    split_ifs <;> omega
  rcases he with he|⟨he,hy⟩
  · subst y
    simp only [agree, sub_self, abs_zero, left, id_eq]
    split_ifs <;> decide
  · subst x; subst y
    simp only [move, left, id_eq, if_true]
    split_ifs <;> decide

private lemma total_dist (n h : ℕ) (hh : h < n) :
    2*(∑ j ∈ range n, |(j:ℤ)-h|) =
    (n:ℤ)*(n-1) - 2*h*((n:ℤ)-1-h) := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    cases h with
    | zero =>
      have base (m : ℕ) : 2*(∑ i ∈ range m, (i:ℤ)) = (m:ℤ)*(m-1) := by
        induction m with
        | zero => simp
        | succ m h => rw [sum_range_succ]; push_cast; linarith
      simpa using base (n+1)
    | succ h =>
      rw [sum_range_succ']
      have step (i : ℕ) : |((i+1:ℕ):ℤ) - (h+1:ℕ)| = |(i:ℤ) - h| := by
        congr 1; omega
      simp only [step, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      have hi := ih h (by omega)
      push_cast
      linarith

theorem splice_cost {P : Layout n} {Q : Layout (n+1)}
    {a : Fin d ↪ Fin n} {b : Fin d ↪ Fin (n+1)} {c : Fin n ↪ Fin (n+1)}
    {z : Fin (n+1)} {u : Equiv.Perm (Fin n)}
    (hn : 0 < n) (move : Splice P Q a b c z u) :
    2*cost P Q (spliceMatch a b c z) ≤ (n:ℤ)*(n-1) := by
  let h : Fin n := ⟨min z.val (n-1),by omega⟩
  have column (s : Fin n) :
      (∑ k, mismatches P Q (spliceMatch a b c z) s k ^ 2) ≤
        |((u s).val:ℤ) - h.val| := by
    change _ ≤ sep id (u s) h
    rw [cut_sep]
    refine sum_le_sum fun k _ => ?_
    let e := left id k (u s) + left id k h - 2*(left id k (u s)*left id k h)
    have bit : e = 0 ∨ e = 1 := by
      unfold e left; split_ifs <;> decide
    have nn : 0 ≤ e := by omega
    have inj : Function.Injective (fun i => P.pos (a i) s) :=
      fun _ _ he => a.injective ((P.col s).injective he)
    let R (i : Fin d) := if P.pos (a i) s = u s then e else 0
    have small : (∑ i, R i) ≤ e := by
      have sub := selected_le (⟨_,inj⟩ : Fin d ↪ Fin n)
        (fun x => if x = u s then e else 0)
        (fun x => by
          change (0:ℤ) ≤ if x = u s then e else 0
          split <;> omega)
      simpa only [R, Function.Embedding.coeFn_mk, sum_ite_eq', mem_univ, if_true] using sub
    have ma : mismatches P Q (spliceMatch a b c z) s k ≤ e :=
      (sum_le_sum (s := univ) (fun i _ => strip (P.pos (a i) s) k (Q.pos (b i) (c s))
        z (u s) h rfl (move s i))).trans small
    have za : 0 ≤ mismatches P Q (spliceMatch a b c z) s k :=
      sum_nonneg fun _ _ => abs_nonneg _
    change _ ≤ e
    have f : mismatches P Q (spliceMatch a b c z) s k = 0 ∨
        mismatches P Q (spliceMatch a b c z) s k = 1 := by omega
    rcases f with z0|z1
    · simpa only [z0,zero_pow (by decide : 2 ≠ 0)] using nn
    · rw [z1,one_pow]; omega
  have result := sum_le_sum (s := univ) fun s _ => column s
  rw [Equiv.sum_comp u (fun j => |(j.val:ℤ) - h.val|),
    Fin.sum_univ_eq_sum_range (fun i => |(i:ℤ)-h.val|) n] at result
  unfold cost
  have hp : 0 ≤ 2*(h.val:ℤ)*((n:ℤ)-1-h.val) :=
    mul_nonneg (by omega) (by omega)
  linarith [total_dist n h.val h.isLt]

theorem splice88 {A : Layout 87} {B : Layout 88}
    (a : Fin 86 ↪ Fin 87) (b : Fin 86 ↪ Fin 88) (c : Fin 87 ↪ Fin 88)
    (z : Fin 88) (u : Equiv.Perm (Fin 87)) (w : Fin 88)
    (move : Splice A B a b c z u) (hw : ∀ s, c s ≠ w)
    (sort : StrictMono fun i => B.pos (b i) w)
    (ha : A.triple = 0) :
    41144 ≤ B.triple := by
  refine large88 (A := A) (spliceMatch a b c z) w hw sort ha ?_
  have he := splice_cost (by decide) move
  norm_num at he
  omega

end Balance.Growth
