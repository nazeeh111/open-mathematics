import PCOverlap

/-!
When the sum of the three weights is larger than ten, every overlap
holds by commutation and cancellation alone. This is independent of
the numerical consistency tests at smaller weights.
-/

namespace UniversalInvolutionGroup.PC

variable {A : Type} {G : GroupLaws A} {g : Ix → A} {s : Nat} {i j k : Ix}
local infixr:70 " * " => G.mul

def Thick (s w x : Nat) := ∀ k ∈ word 268 x, s ≤ k.val ∧ w ≤ table.weight k

theorem thick_corr (ij : i < j) (h : s ≤ j.val+1) :
    Thick s (table.weight j + table.weight i) (table.tail j i) := by
  intro k hk
  have a := table_graded j i ij k hk
  exact ⟨Nat.le_trans h a.1,a.2⟩

theorem arrange {x y a b : A} (h : G.Commutes y a) :
    (x*y)*(a*b) = (x*a)*(y*b) := by
  rw [G.assoc, ← G.assoc y,show y*a = a*y from h,G.assoc,G.assoc]

theorem shifted_interchange (x y a b c : A)
    (rule : G.comm x y = c)
    (ay : G.Commutes a y) (bx : G.Commutes b x) (ab : G.Commutes a b)
    (ca : G.Commutes c a) (cb : G.Commutes c b) :
    G.comm (x*a) (y*b) = c := by
  apply comm_of_exchange
  rw [arrange ay, G.interchange x y, rule, G.assoc (G.mul y x),
    show c*(a*b) = (a*b)*c from G.commutes_mul ca cb, show a*b = b*a from ab,
    ← G.assoc, arrange bx]

namespace Valid

variable (V : Valid table s G g)
include V

theorem large (u v : Ix) (hu : s ≤ u.val) (hv : s ≤ v.val)
    (w : 10 < table.weight u + table.weight v) : G.Commutes (g u) (g v) := by
  rcases Nat.lt_trichotomy v.val u.val with lt|e|lt
  · apply G.comm_eq_one_iff.mp
    rw [V.row u v hv lt, table_empty_nat lt w, repr_zero]
  · rw [Fin.ext e]; rfl
  · apply Eq.symm
    apply G.comm_eq_one_iff.mp
    rw [V.row v u hu lt, table_empty_nat lt (by omega), repr_zero]

theorem large_word {x w : Nat} (u : Ix) (hu : s ≤ u.val) (h : Thick s w x)
    (big : 10 < table.weight u + w) : G.Commutes (g u) (repr G g x) := by
  apply eval_commutes
  intro k hk
  have a := h k hk
  exact V.large _ _ hu a.1 (by omega)

theorem large_words {x y w z : Nat} (h : Thick s w x) (p : Thick s z y)
    (big : 10 < w + z) : G.Commutes (repr G g x) (repr G g y) := by
  apply Eq.symm
  apply eval_commutes
  intro u hu
  have a := h _ hu
  exact (V.large_word _ a.1 p (by omega)).symm

theorem thick_square {w x : Nat} (a : Thick s w x) (h : 5 < w) :
    square G.mul (repr G g x) = G.one := by
  have sq (l : List Ix) (b : ∀ k ∈ l, s ≤ k.val ∧ w ≤ table.weight k) :
      square G.mul (eval G g l) = G.one := by
    induction l with
    | nil => exact G.oneMul G.one
    | cons j l ih =>
      have hj := b j List.mem_cons_self
      have tail (k : Ix) (hk : k ∈ l) := b _ (List.mem_cons_of_mem j hk)
      have hc : G.Commutes (g j) (eval G g l) := by
        apply eval_commutes
        intro k hk
        have hk' := tail k hk
        exact V.large _ _ hj.1 hk'.1 (by omega)
      change square G.mul (G.mul (g j) (eval G g l)) = _
      rw [G.square_mul_of_commutes hc, V.sq _ hj.1, G.oneMul, ih tail]
  exact sq _ a

omit V in
theorem thick_fixed {x w : Nat} (h : Thick (i.val+1) w x)
    (big : 10 < table.weight i + w) :
    repr G (twist table G g i) x = repr G g x := by
  have fix (r : Ix) (hr : r ∈ word 268 x) : twist table G g i r = g r := by
    have a := h _ hr
    rw [twist, table_empty_nat (show i < r from a.1) (by omega),repr_zero,G.mulOne]
  exact (Hom.identity G).on_eval (fun u hu => fix u hu)

end Valid

namespace Valid

variable (V : Valid table (i.val+1) G g)
include V

theorem large_second (ij : i < j) (big : 10 < table.weight i + table.weight i + table.weight j) :
    twist table G (twist table G g i) i j = g j := by
  have h := thick_corr ij (show i.val+1 ≤ j.val+1 from Nat.le_succ_of_le ij)
  have wt := (table_bounds j).1
  rw [twist,twist,thick_fixed h (by omega),G.assoc,
    show repr G g (table.tail j i) * repr G g (table.tail j i) = G.one
      from V.thick_square h (by omega),G.mulOne]

theorem large_image_square (ij : i < j)
    (big : 10 < table.weight i + table.weight j + table.weight j) :
    square G.mul (twist table G g i j) = G.one := by
  have h := thick_corr ij (show i.val+1 ≤ j.val+1 from Nat.le_succ_of_le ij)
  have wt := (table_bounds i).1
  rw [twist, G.square_mul_of_commutes (V.large_word j ij h (by omega)), V.sq j ij,
    V.thick_square h (by omega), G.oneMul]

theorem large_image_row (ij : i < j) (jk : j < k)
    (big : 10 < table.weight i + table.weight j + table.weight k) :
    G.comm (twist table G g i k) (twist table G g i j) =
      repr G (twist table G g i) (table.tail k j) := by
  have ik := Fin.lt_trans ij jk
  have h := thick_corr ij (show i.val+1 ≤ j.val+1 from Nat.le_succ_of_le ij)
  have p := thick_corr ik (show i.val+1 ≤ k.val+1 from Nat.le_succ_of_le ik)
  have q := thick_corr jk (show i.val+1 ≤ k.val+1 from Nat.le_succ_of_le ik)
  rw [thick_fixed q (by omega)]
  exact shifted_interchange _ _ _ _ _ (V.row k j ij jk)
    (V.large_word j ij p (by omega)).symm (V.large_word k ik h (by omega)).symm
    (V.large_words p h (by omega)) (V.large_words q p (by omega)) (V.large_words q h (by omega))

end Valid

def CoversOverlaps (err : Errors) : Prop :=
  ∀ i j k : Ix, i ≤ j → j ≤ k → i < k →
    table.weight i + table.weight j + table.weight k ≤ 10 → Pass err i j k

theorem stable_of_coverage {err : Errors} (h : CoversOverlaps err) (i : Ix) : Stable table i := by
  constructor
  · intro A G g V
    constructor
    · intro j ij
      have lt : i < j := ij
      by_cases q : table.weight i + table.weight j + table.weight j ≤ 10
      · exact V.image_square lt (h i j j (Fin.le_of_lt lt) (Fin.le_refl _) lt q)
      · exact V.large_image_square lt (by omega)
    · intro k j ij jk
      have lt : i < j := ij
      by_cases q : table.weight i + table.weight j + table.weight k ≤ 10
      · exact V.image_row lt jk
          (h i j k (Fin.le_of_lt lt) (Fin.le_of_lt jk) (Fin.lt_trans lt jk) q)
      · exact V.large_image_row lt jk (by omega)
  · intro A G g V j ij
    by_cases q : table.weight i + table.weight i + table.weight j ≤ 10
    · exact V.second ij (h i i j (Fin.le_refl _) (Fin.le_of_lt ij) ij q)
    · exact V.large_second ij (by omega)

end UniversalInvolutionGroup.PC
