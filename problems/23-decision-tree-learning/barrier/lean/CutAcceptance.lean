import Direct.CutUniform

/-! Independent checks on the interface of the rank and projection proofs. -/

open Finset Direct.Cut
open scoped Classical
noncomputable section
namespace CheckCut

variable {I : Type}

theorem lower (t : Direct.Budget.Tree I) (h : 0 < t.rank) :
    2^t.rank ≤ 2*buds t := price t h

theorem atDepth (l r : ℕ) :
    2^l * profile (3*(r+l)) r ≤ 2^(3*(r+l)) := cutoff_nums rfl

section
variable [DecidableEq I] {S : Finset I} {C : Set (Word I)}
  {f : Word I → Bool} {r d : ℕ} {A : Rules I}

theorem side (h : fits S C f r) (i : I) (b : Bool) :
    fits (S.erase i) (face C i b) f r := restrict_fit h i b

theorem cheap (h : fits S C f r)
    (live : ¬ ∃ b, ∀ x ∈ C, f x = b) :
    0 < r ∧ ∃ i ∈ S, ∃ b, fits (S.erase i) (face C i b) f (r-1) :=
  offer h live

theorem commit (ok : ready A f d S C) (fit : fits S C f r) :
    ∃ t : Direct.Budget.Tree I, search A d S C r = some t ∧
      t.fresh ∧ t.only (· ∈ S) ∧ t.rank ≤ r ∧ t.depth (fun _ => 1) ≤ d :=
  build ok fit

theorem names (t : Direct.Budget.Tree I) (h : t.rank ≤ r) :
    (keys (prune d t)).card < profile d r := few_names d r t h

variable [Fintype I]

theorem half (h : flat S C) {j : I} (hj : j ∈ S) (b : Bool) :
    2 * mass (face C j b) = mass C := twice h hj b

theorem costs {t : Direct.Budget.Tree I} {e : ℕ}
    (trace : Run A d S C r t) (flatness : flat S C) (ok : honest A f e d S C) :
    2^d * err f t.read C ≤ profile d r * (2^d*e + mass C) :=
  loss trace flatness ok

theorem replaceCost (g : Word I → Bool) (D : Finset I) :
    changes g D ≤ space I * ∑ i ∈ D, mass (switched g i) :=
  hybrid g D

theorem oneWord {U H : Finset I} {B : Set (Word I)} {k a : ℕ}
    (core : Core f U B)
    (pay : k * ((∑ i ∈ U \ H, mass (switched f i)) + mass B) ≤ a) :
    ∃ z, k * err f (fun x => f (mixer (univ \ H) x z)) Set.univ ≤ a :=
  good_fix core pay

theorem deepCount (t : Direct.Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r) :
    2^d * mass (deep d t) ≤ profile d r * space I :=
  total_deep d r t fr cap

theorem estimate {w : I → ℕ} {W : Scores I} {k q l T : ℕ}
    (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d)
    (pk : 0 < k) (pq : 0 < q)
    (den : 32 * 2^d * 2^l * profile T r * q = k * space I)
    (t : Direct.Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r)
    (ok : estimates w t.read k q)
    (lab : accurate W t.read k (8*profile T r*q) d (head w q) Set.univ) :
    (head w q).card < profile T r ∧
    ∃ h : Direct.Budget.Tree I,
      search (decideLeaf W (8*profile T r*q)) d (head w q) Set.univ r = some h ∧
      h.fresh ∧ h.only (· ∈ head w q) ∧ h.rank ≤ r ∧ h.depth (fun _ => 1) ≤ d ∧
      2^l * err t.read h.read Set.univ ≤ 2 * space I :=
  rank_error hd ht pd pk pq den t fr cap ok lab
end
end CheckCut

#print axioms CheckCut.lower
#print axioms CheckCut.atDepth
#print axioms CheckCut.side
#print axioms CheckCut.cheap
#print axioms CheckCut.commit
#print axioms CheckCut.names
#print axioms CheckCut.half
#print axioms CheckCut.costs
#print axioms CheckCut.replaceCost
#print axioms CheckCut.oneWord
#print axioms CheckCut.deepCount
#print axioms CheckCut.estimate
