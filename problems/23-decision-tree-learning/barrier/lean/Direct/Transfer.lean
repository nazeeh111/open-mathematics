import Direct.Cover
import Direct.Pointer

/-!
The direct balanced gap from an incidence system, with a uniform cube
on Fin n and explicit padding. All leaf and mass inequalities are integer
statements. The representation can be evaluated without a cover.
-/

open Finset UniformBarrier

namespace Direct.Pointer

variable {R J : Type} [Fintype R] [Fintype J] (members : J → Finset R)

/-- A uniform honest learner need not return a syntactically minimal tree.
The result uses any size cap giving the indicated numerical margin. -/
def Gap (f : Input (Fin n) → Bool) (P Q : Prop) (K W : ℕ) : Prop :=
  2 * (univ.filter fun x => f x = true).card = 2^n ∧
  (P → Builds (fun y => f y = true) n) ∧ (Q → Far f K W)

def Covered (k : ℕ) : Prop :=
  ∃ U : Finset R, U.card ≤ k ∧ ∀ j, ∃ r ∈ U, r ∈ members j

/-- A finite form of the reduction from arbitrary Set Cover.
Unused ordered pairs of rows are included as dummy raw coordinates. -/
theorem transfer {k K W n p w b B : ℕ}
    (live : ∀ j, (members j).Nonempty) (freq : ∀ j, (members j).card ≤ w)
    (cap : Fintype.card R ≤ p*B) (rare : 2 * Fintype.card J ≤ 2^b)
    (width : w*(b+B) ≤ W)
    (space : Fintype.card R*b + Fintype.card R*Fintype.card R + 1 ≤ n)
    (fit : 2 * (2^k*(2^b*(1+W))^p) ≤ n) :
    ∃ f : Input (Fin n) → Bool,
      Gap f (Covered members k) (¬ Covered members K) K W := by
  classical
  let e := Fintype.equivFin R
  letI : LinearOrder R := LinearOrder.lift' e e.injective
  obtain ⟨cl,hcl⟩ := Layout.clusters B cap
  obtain ⟨nm⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card J ≤ Fintype.card (Input (Fin b)) by simpa [Input, Fintype.card_fun] using (Nat.le_trans (show Fintype.card J ≤ 2 * Fintype.card J by omega) rare))
  have fits : ∀ j, (support members cl b j).card ≤ W := fun j => (support_size members cl b hcl freq j).trans width
  have dim : Fintype.card (Raw R b) + 1 ≤ n := by simpa only [Raw, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using space
  obtain ⟨f,bal,yes,no⟩ := pad_to_n (D := K) (W := W) (answer members cl nm) dim fit
  refine ⟨f,bal,?_,?_⟩
  · rintro ⟨U,hs,hc⟩
    exact yes (exact_tree members cl nm fits nm.injective U hs hc)
  intro notCovered
  apply no
  have miss : ∀ U : Finset R, U.card ≤ K → ∃ j, ∀ r ∈ U, r ∉ members j := by
    intro U hs
    by_contra! all
    exact notCovered ⟨U,hs,all⟩
  exact (dense members cl nm fits miss).error (zeros members cl nm live rare)

end Direct.Pointer

namespace Direct.Scheme

variable {V P B L A I C : Type} (G : Scheme V P B L A I)

def Repairs (e l : ℕ) : Prop :=
  ∀ E : Finset P, E.card ≤ e → ∀ v : V, ∃ R : Finset P,
    R.card ≤ l ∧ (∀ i ∈ R, i ∉ E) ∧ ∀ x, x v = ∑ i ∈ R, G.code x i

/-- Exceptions, a common set of center indices, and a separate
short implication witness for each surviving position. -/
def Links (K e t j : ℕ) : Prop :=
  ∀ M : Finset (Row B L A), M.card ≤ K →
    ∃ (E : Finset P) (center : Fin j → P) (rep : P → Fin j), E.card ≤ e ∧
    ∀ i ∉ E, ∃ S : Finset B, S.card ≤ t ∧
      ∀ x, Pass (G.allows M) S x → G.code x i = G.code x (center (rep i))

variable [Fintype B] [Fintype L] [Fintype A] [Fintype C]
    [DecidableEq B] [DecidableEq L] [DecidableEq A]

theorem solve (cs : C → Clause V) {K z j l t e : ℕ}
    (recov : G.Repairs e l) (links : G.Links K e t j)
    (roomB : (j+1)^3 * (3*(l*t)) ≤ z) (roomC : (j+1)^3 ≤ z)
    (hc : Pointer.Covered (G.incidence cs z) K) :
    ∃ x, ∀ c, Sat (cs c) x := by
  obtain ⟨M,cost,cover⟩ := hc
  obtain ⟨erase,center,rep,small,path⟩ := links M cost
  choose R short disjoint repair using recov erase small
  obtain ⟨y,hy⟩ := G.decode cs M cover center rep R repair short (fun v i h => path i (disjoint v i h)) (by simpa using roomB) (by simpa using roomC)
  exact ⟨_,hy⟩

/-- The public tests determine a balanced target before invoking
the learner. The hypotheses on erasures and blocks are independent
of the truth of the formula. -/
theorem balanced_gap (cs : C → Clause V) {K z j l t e n W p b D : ℕ}
    [Fintype (G.Element cs z)]
    (recov : G.Repairs e l) (links : G.Links K e t j)
    (roomB : (j+1)^3 * (3*(l*t)) ≤ z) (roomC : (j+1)^3 ≤ z)
    (live : ∀ a, (G.incidence cs z a).Nonempty)
    (cap : Fintype.card (Row B L A) ≤ p*D)
    (rare : 2 * Fintype.card (G.Element cs z) ≤ 2^b)
    (width : z * (Fintype.card L * Fintype.card A) * (b+D) ≤ W)
    (space : Fintype.card (Row B L A)*b + Fintype.card (Row B L A)*Fintype.card (Row B L A) + 1 ≤ n)
    (fit : 2 * (2^(Fintype.card B * Fintype.card L)*(2^b*(1+W))^p) ≤ n) :
    ∃ f : Input (Fin n) → Bool,
      Pointer.Gap f (∃ x, ∀ c, Sat (cs c) x) (¬ ∃ x, ∀ c, Sat (cs c) x) K W := by
  obtain ⟨f,bal,yes,no⟩ := Pointer.transfer (K := K) (G.incidence cs z) live (G.frequency cs z) cap rare width space fit
  refine ⟨f,bal,fun h => yes (G.complete cs z h),?_⟩
  intro bad
  exact no (fun h => bad (G.solve cs recov links roomB roomC h))

end Direct.Scheme
