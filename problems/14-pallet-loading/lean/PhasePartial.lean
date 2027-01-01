import PhaseSweep

/-! At a partial search node, a vertical cut consists of some completed
retiled gaps, one unfinished replacement, and an unchanged suffix.
The current gap may have different total heights on its two sides. -/
namespace PalletLoading.Phase
open List
variable {a b x i j n m u v L R D H K : ℕ} {w y z : Words}

/-- One unfinished gap at phase x. The unchanged suffix can include the
old tile straddling the stopping height, counted at its full height. -/
structure Partial (a b x : ℕ) (before after : Words) : Prop where
  first : ∃ p s : List ℕ, ∃ i u : ℕ,
    before.A = p ++ replicate i (x%b) ++ s ∧ after.A = p ++ replicate u (x%b) ++ s
  second : ∃ p s : List ℕ, ∃ j v : ℕ,
    before.B = p ++ replicate j (x%a) ++ s ∧ after.B = p ++ replicate v (x%a) ++ s

private theorem charge_partial {z w w' : List ℕ} {c : ℕ}
    (past : Edits b z w n)
    (part : ∃ p s : List ℕ, ∃ i u : ℕ,
      w = p ++ replicate i c ++ s ∧ w' = p ++ replicate u c ++ s) :
    ∃ k, Edits b z w' k ∧ k ≤ n+1 := by
  obtain ⟨p,s,i,u,rfl,rfl⟩ := part
  exact ⟨_,Edits.step (v:=u) past,Nat.add_le_add_left (price_le b i u) n⟩

private theorem hybrid_arithmetic {rA rB p q a' b' h d L : ℕ}
    (ha : rA ≤ 2 * (p + a' + 1) - 1) (hb : rB ≤ 2 * (q + b' + 1) - 1)
    (sum : a' + b' ≤ h+1) (hp : p+L ≤ 2*d+1) (hq : q+L ≤ 2*d+1) :
    rA + rB + 4*L ≤ 2*h + 8*d + 8 := by omega

/-- When the two projected lengths include at most one protruding old
tile, their combined quotient budget grows by at most one. -/
theorem partial_height (ha : 0 < a) (hb : 0 < b)
    (reach : z.height a b ≤ H+max a b) :
    z.A.length / b + z.B.length / a ≤ H/(a*b)+1 := by
  have max_le : max a b ≤ a*b := by
    exact max_le (Nat.le_mul_of_pos_right a hb) (Nat.le_mul_of_pos_left b ha)
  have h := height_budget (z:=z) ha hb (H:=H+a*b) (by omega)
  rw [Nat.add_div_right _ (Nat.mul_pos ha hb)] at h
  exact h

/-- A partial column, including unsuccessful branches. The cut witness
contains only completed gaps and continuing tiles. Remaining old letters
can be put in its unchanged suffix, omitting unprocessed vacancies.
The left charge l cannot exceed the previous column's R holes. -/
theorem partial_bound {f g l r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cop : Nat.Coprime a b)
    (path : Sweep a b (constant m n f g) L w R D)
    (complete : Cut a b x w y l r) (old : l ≤ R) (new : D+r ≤ K)
    (current : Partial a b x y z)
    (reach : z.height a b ≤ H+max a b) :
    z.runCount + 4*L ≤ 2*(H/(a*b)) + 8*K + 8 := by
  obtain ⟨p,q,pa,pb,hp,hq⟩ := path.edits cop
  obtain ⟨s,t,sa,sb,hs,ht⟩ := complete.edits cop
  obtain ⟨e,ea,he⟩ := charge_partial (pa.compose sa) current.first
  obtain ⟨f',eb,hf⟩ := charge_partial (pb.compose sb) current.second
  change Edits b (replicate m f) z.A e at ea
  change Edits a (replicate n g) z.B f' at eb
  exact hybrid_arithmetic (phase_runs hb ea) (phase_runs ha eb)
    (partial_height ha hb reach) (by omega) (by omega)

#print axioms partial_height
#print axioms partial_bound
end PalletLoading.Phase
