import Monotone.Uniform
import Monotone.Transcript

/-! A simultaneous lower bound for all high slots and the positions
in a minimal enabling set. A signed sum plays the role of the top
multilinear coefficient. The path conclusion carries an actual input,
even if the tree uses repeated tests. -/
namespace CubeTree.PrivateMarks

open Tree Finset
variable {I J : Type} [DecidableEq I]

/-- Positions inspected on the computation selected by x. -/
def asked (x : I → Bool) : Tree I → Finset I
  | .leaf _ => ∅
  | .ask i a b => insert i (if x i then asked x b else asked x a)

variable [Fintype I]

def sign (x : I → Bool) : ℤ := ∏ i, if x i then (1 : ℤ) else -1

def top (f : (I → Bool) → ℤ) : ℤ := ∑ x, sign x * f x

theorem flip_sign (i : I) (x : I → Bool) :
    sign (toggle i x) = -sign x := by
  have eq : (∏ j ∈ univ.erase i, if toggle i x j then (1 : ℤ) else -1) =
      ∏ j ∈ univ.erase i, if x j then (1 : ℤ) else -1 := by
    refine prod_congr rfl (fun j hj => ?_)
    have h : i ≠ j := Ne.symm (mem_erase.mp hj).1
    simp [toggle,h]
  unfold sign
  rw [← mul_prod_erase univ (fun j => if toggle i x j then (1 : ℤ) else -1) (mem_univ i),
      ← mul_prod_erase univ (fun j => if x j then (1 : ℤ) else -1) (mem_univ i), eq]
  cases h : x i <;> simp [toggle,h]

theorem missing (f : (I → Bool) → ℤ) (i : I)
    (same : ∀ x, f (toggle i x) = f x) : top f = 0 := by
  have eq : top f = -top f := by
    unfold top
    conv_lhs => rw [← Equiv.sum_comp (turn i) (fun x => sign x * f x)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    change sign (toggle i x) * f (toggle i x) = -(sign x * f x)
    rw [same, flip_sign, neg_mul]
  omega

def misses (t : Tree I) (x : I → Bool) : ℤ := if t.eval x then 0 else 1

/-- A nonzero signed sum forces a path through any set of bits not
yet conditioned on. The input still satisfies the prefix condition. -/
theorem path (t : Tree I) (R : Finset I) (p : (I → Bool) → ℤ)
    (free : ∀ i ∈ R, ∀ x, p (toggle i x) = p x)
    (live : top (fun x => p x * misses t x) ≠ 0) :
    ∃ x, p x ≠ 0 ∧ R ⊆ asked x t := by
  induction t generalizing R p with
  | leaf b =>
    have empty : R = ∅ := by
      by_contra ne
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
      apply live
      apply missing _ i
      intro x
      simp [misses, Tree.eval, free i hi x]
    by_contra bad
    apply live
    unfold top
    apply sum_eq_zero
    intro x _
    have off : p x = 0 := by
      by_contra ne
      exact bad ⟨x, ne, by simp [empty]⟩
    simp [off]
  | ask i a b ha hb =>
    let q (e : Bool) (x : I → Bool) : ℤ := if x i = e then p x else 0
    have still (e : Bool) : ∀ j ∈ R.erase i, ∀ x, q e (toggle j x) = q e x := by
      intro j hj x
      obtain ⟨ne,h⟩ := mem_erase.mp hj
      have eq : toggle j x i = x i := by simp [toggle,ne]
      simp only [q,eq,free j h x]
    have split : top (fun x => p x * misses (Tree.ask i a b) x) =
        top (fun x => q false x * misses a x) + top (fun x => q true x * misses b x) := by
      unfold top
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      cases h : x i <;> simp [q,misses,Tree.eval,h]
    rw [split] at live
    have lift (e : Bool) (x : I → Bool) (on : q e x ≠ 0) :
        x i = e ∧ p x ≠ 0 := by
      by_cases eq : x i = e
      · exact ⟨eq, by simpa [q,eq] using on⟩
      exact False.elim (on (by simp [q,eq]))
    have add (S : Finset I) (sub : R.erase i ⊆ S) : R ⊆ insert i S := by
      intro j hj
      by_cases eq : j = i
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert.mpr (Or.inr (sub (mem_erase.mpr ⟨eq,hj⟩)))
    by_cases zero : top (fun x => q false x * misses a x) = 0
    · rw [zero, zero_add] at live
      obtain ⟨x,hx,sub⟩ := hb _ _ (still true) live
      obtain ⟨eq,nz⟩ := lift _ x hx
      exact ⟨x,nz,by simpa [asked,eq] using add _ sub⟩
    obtain ⟨x,hx,sub⟩ := ha _ _ (still false) zero
    obtain ⟨eq,nz⟩ := lift _ x hx
    exact ⟨x,nz,by simpa [asked,eq] using add _ sub⟩

/-- Change each complementary factor to the negative of its
uncomplemented factor. The discarded summand omits a private bit. -/
theorem expand (A : Finset J) (f : J → (I → Bool) → ℤ) (mark : J → I)
    (own : ∀ j ∈ A, ∀ k ∈ A, k ≠ j → ∀ x, f k (toggle (mark j) x) = f k x)
    (p : (I → Bool) → ℤ)
    (free : ∀ j ∈ A, ∀ x, p (toggle (mark j) x) = p x) :
    top (fun x => p x * ∏ j ∈ A, (1 - f j x)) =
      (-1 : ℤ)^A.card * top (fun x => p x * ∏ j ∈ A, f j x) := by
  classical
  induction A using Finset.induction_on generalizing p with
  | empty => simp
  | @insert j B out ih =>
    have rest : ∀ u ∈ B, ∀ k ∈ B, k ≠ u →
        ∀ x, f k (toggle (mark u) x) = f k x :=
      fun u hu k hk => own u (mem_insert_of_mem hu) k (mem_insert_of_mem hk)
    have zero : top (fun x => p x * ∏ k ∈ B, (1 - f k x)) = 0 := by
      apply missing _ (mark j)
      intro x
      dsimp only
      rw [free j (mem_insert_self _ _)]
      apply congrArg (fun z => p x * z)
      refine prod_congr rfl (fun k hk => ?_)
      rw [own j (mem_insert_self _ _) k (mem_insert_of_mem hk)
        (fun eq => out (eq ▸ hk)) x]
    have step := ih rest (fun x => p x * f j x) (by
      intro k hk x
      dsimp only
      rw [free k (mem_insert_of_mem hk),own k (mem_insert_of_mem hk) j
        (mem_insert_self _ _) (fun eq => out (eq.symm ▸ hk)) x])
    have diff : top (fun x => p x * ∏ k ∈ insert j B, (1 - f k x)) =
        top (fun x => p x * ∏ k ∈ B, (1 - f k x)) -
        top (fun x => p x * f j x * ∏ k ∈ B, (1 - f k x)) := by
      unfold top
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      dsimp only
      rw [prod_insert out]
      ring
    rw [diff, zero, step, card_insert_of_not_mem out, pow_succ]
    simp only [prod_insert out, ← mul_assoc]
    ring

/-- Once simultaneous success requires the all-ones input, a tree
for the OR of the groups has an actual evaluation reading all bits. -/
theorem simultaneous (t : Tree I) (A : Finset J) (hit : J → (I → Bool) → Bool)
    (mark : J → I)
    (own : ∀ j ∈ A, ∀ k ∈ A, k ≠ j → ∀ x, hit k (toggle (mark j) x) = hit k x)
    (only : ∀ x, (∀ j ∈ A, hit j x = true) ↔ x = fun _ => true)
    (exactTree : ∀ x, t.eval x = true ↔ ∃ j ∈ A, hit j x = true) :
    ∃ x, asked x t = univ := by
  classical
  let val (j : J) (x : I → Bool) : ℤ := if hit j x then 1 else 0
  have conjunction (x : I → Bool) :
      (∏ j ∈ A, val j x) = if x = (fun _ => true) then (1 : ℤ) else 0 := by
    split
    · rename_i eq
      exact prod_eq_one (fun j hj => by simp [val, (only x).mpr eq j hj])
    · rename_i ne
      have bad := mt (only x).mp ne
      push_neg at bad
      obtain ⟨j,hj,miss⟩ := bad
      exact prod_eq_zero hj (by simp [val,miss])
  have complement (x : I → Bool) :
      misses t x = ∏ j ∈ A, (1 - val j x) := by
    by_cases pos : t.eval x = true
    · obtain ⟨j,hj,ok⟩ := (exactTree x).mp pos
      have z : (∏ j ∈ A, (1 - val j x)) = 0 := prod_eq_zero hj (by simp [val,ok])
      rw [z]
      simp [misses,pos]
    have off : ∀ j ∈ A, hit j x ≠ true :=
      fun j hj h => pos ((exactTree x).mpr ⟨j,hj,h⟩)
    have all : (∏ j ∈ A, (1 - val j x)) = 1 :=
      prod_eq_one (fun j hj => by simp [val,off j hj])
    rw [all]
    simp [misses,pos]
  have leading : top (fun x => (1 : ℤ) * ∏ j ∈ A, val j x) = 1 := by
    simp [top,conjunction,mul_ite,sign]
  have nz : top (fun x => (1 : ℤ) * misses t x) ≠ 0 := by
    have e := expand A val mark (fun j hj k hk ne x => by
      simp only [val,own j hj k hk ne x]) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [complement,e,leading,mul_one]
    exact pow_ne_zero _ (by decide)
  obtain ⟨x,_,sub⟩ := path t univ (fun _ => 1) (fun _ _ _ => rfl) nz
  exact ⟨x, Subset.antisymm (subset_univ _) sub⟩

end CubeTree.PrivateMarks
