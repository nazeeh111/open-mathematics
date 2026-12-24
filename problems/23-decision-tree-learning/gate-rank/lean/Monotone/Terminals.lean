import Monotone.RankSearch
import Monotone.Exceptional
import Monotone.Uniform

/-! A search whose partial labels may be certified by a comparison tree on
a strict subset of the inputs. The returned guarantee counts all inputs.
For the partial-label application R permits either answer at a missed term. -/
namespace CubeTree.RankSearch
open Tree Product Finset
variable {I : Type} [DecidableEq I] [Fintype I]
  {P : Word I → Prop} {stop : Stop I} {xs : List I} {k d : ℕ} {R : Rel I}

theorem terminal (ref : Tree I)
    (locked : fixed (state P []) xs)
    (sep : ∀ q, stop q 0 = none → Live (state P q) (fun x => ref.eval x))
    (cert : ∀ q j b, stop q j = some b → ∀ x, agrees q x → R x b)
    (bound : 2*ref.positives ≤ 2^k)
    (target : Word I → Bool) (E : Finset (Word I))
    (outside : ∀ x b, R x b → x ∉ E → b = target x) :
    ∃ u, solve stop d k xs [] = some u ∧ u.fresh ∧ u.leaves ≤ 2^d ∧
      u.rank ≤ k ∧
      4^d * (u.bad target).card ≤ 4^d * E.card + 3^d * 2^k * Fintype.card (Word I) := by
  obtain ⟨z,hz,hk⟩ := sparse_bound ref k bound
  obtain ⟨u,hu,fr,_,ru,sz,good⟩ :=
    search (d:=d) sep cert locked z hk (fun x _ => hz x)
  refine ⟨u,hu,fr,sz,ru,?_⟩
  have sub : u.bad target ⊆ E ∪ u.deep d := by
    intro x hx
    by_cases e : x ∈ E
    · exact mem_union_left _ e
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp hx).2
    cases b : u.long x d with
    | true => rfl
    | false => exact (h (outside x _ (good x (by simp [agrees]) b) e)).elim
  calc
    _ ≤ 4^d * (E.card + (u.deep d).card) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))
    _ = _ := Nat.mul_add _ _ _
    _ ≤ 4^d * E.card + 3^d * 2^u.rank * Fintype.card (Word I) :=
      Nat.add_le_add_left (u.volume d fr) _
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ru))) _

end CubeTree.RankSearch
