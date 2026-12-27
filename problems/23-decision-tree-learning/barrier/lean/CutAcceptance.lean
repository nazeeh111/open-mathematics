import Direct.CutBatch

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

section
variable [DecidableEq I] [Fintype I] {S P G M : Finset I}
  {f : Word I → Bool} {a d k r u q : ℕ} {W : Scores I} {C : Set (Word I)}

theorem impossible (m : voting f G M r) (wide : M.card+1 = 2*r)
    (dis : Disjoint M G) (fresh : Disjoint P G) (tiny : G.card ≤ 2)
    (few : P.card + u ≤ r) (low : (P ∩ M).card + u < r)
    (free : Disjoint S P) (room : u+2 < d)
    (ok : safe_scores W f k a (r+2))
    (strict : 2^(3*r+1) * (3*a) < k * space I) (y : Word I) :
    search (decideLeaf W a) d S (box P y) u = none :=
  obstruct m wide dis fresh tiny few low free room ok strict y

theorem count_box (x : Word I) :
    2^P.card * mass (box P x) = space I := cube_size P x

theorem any_rank {A : Rules I} {e : ℕ} {t : Direct.Budget.Tree I}
    (s : search A d S C r = some t) (fl : flat S C)
    (valid : honest A f e d S C) (limit : q*profile d r ≤ 2^d)
    (charge : 2^d*e ≤ mass C) : good f q r d S C t :=
  accepted s fl valid limit charge

theorem combine (small : P ⊆ S)
    (cells : ∀ x, possible f q r d (S \ P) (fixOn C P x)) :
    possible f q (r+P.card) (d+P.card) S C :=
  glue_group small cells

theorem transfer {A E : Terminal I} {w v : Measure I} {b g e : ℕ}
    (given : Groups E w g b S C) (margin : 2*e < g)
    (near : ∀ F U, closeTable w v e F U)
    (terminal : ∀ U F, E U F → A U F)
    (trusted : ∀ U F, A U F → possible f q r d U F) :
    possible f q (r+b) (d+b) S C :=
  grouped_solution (recover_prefixes given margin near terminal) trusted
end

theorem visits (b : ℕ) :
    1 + (∑ j ∈ range b, 2^(j+1) * 4^(b-(j+1))) ≤ 4^b := group_visits b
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
#print axioms CheckCut.impossible
#print axioms CheckCut.count_box
#print axioms CheckCut.any_rank
#print axioms CheckCut.combine
#print axioms CheckCut.transfer
#print axioms CheckCut.visits
