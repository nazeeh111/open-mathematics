import Direct.FitFinite

/-!
# A consumer of the finite learning guarantee

The final statement spells out the word count, admissible sample
size, accuracy on the entire cube, number of rounds, ordinary leaf
count and entry budgets. The sample is fixed before the target.
-/

open Finset UniformBarrier Direct.Fit
open Direct.Repetition.Cut Direct.Repetition.Prune
namespace CheckFit

section
variable {I : Type} [DecidableEq I] [Fintype I]

theorem phase {q r m : ℕ} (U : Finset (Face I)) (B : Finset I)
    (tags : Face I → I → Fin q) (menu : Face I → Finset I)
    (size : ∀ F, (menu F).card ≤ m)
    (link : ∀ F ∈ U, ∀ i ∈ pins F, i ∉ B →
      i ∈ menu (before F (tags F) (tags F i)))
    (few : ∀ F ∈ U, (pins F \ B).card ≤ r) :
    U.card ≤ (1 + 2*q)^B.card * (1 + 2*q*m)^r :=
  phase_card_le U B tags menu size link few

theorem sensitivity (v : DT I) (F : Face I) (h : ℕ) :
    (∑ i, influence v.run F i) ≤ 2 * (h:ℚ) * minority v.run F + (v.leaves:ℚ) / 2^h :=
  total_influence_minority v F h

theorem edge_estimate {J : Type} [Fintype J] {w : J → Input I} {δ : ℚ}
    (sample : Regular w δ) (v : DT I) (F : Face I) (i : I) :
    |edge w v.run F i - influence v.run F i| ≤ (v.leaves:ℚ)^2 * δ :=
  sample.edge_le v le_rfl F i

end

theorem field {K : Type} [Field K] [Fintype K] {z : K → Bool}
    (nz : IsBitCharacter z) {n : ℕ} (T : Finset (Fin n)) (ne : T.Nonempty) :
    |empirical (fieldSample n z) (parity T)| ≤ ((n - 1 : ℕ) : ℚ) / Fintype.card K :=
  nz.parity_le ne

section
variable {I : Type} [LinearOrder I] [Fintype I]

theorem fit {J : Type} [Fintype J] {w : J → Input I}
    (p : Plan) {ν δ : ℚ} (legal : Valid p ν) (data : Regular w δ)
    (precise : (p.s:ℚ)^2 * δ ≤ ν) (T : DT I) (small : T.leaves ≤ p.s) :
    let o := fitOnce p w T.run
    Fresh o blank ∧ o.leaves ≤ p.s ∧ depth o ≤ p.h ∧
      Supported (fun F i => 0 < influence T.run F i) blank o ∧
      dist T.run o.run ≤ p.β * minority T.run blank + p.α :=
  fit_once legal T small (legal.accurate data precise T small)

theorem optimizer (ok : Face I → I → Bool) (price : Face I → Bool → ℚ)
    (d s : ℕ) (one : 1 ≤ s) :
    let o := Opt.solve ok price d s
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    Supported (fun F i => ok F i = true) blank o ∧
    ∀ v : DT I, Fresh v blank → depth v ≤ d → v.leaves ≤ s →
      Supported (fun F i => ok F i = true) blank v →
      Opt.score price blank o ≤ Opt.score price blank v :=
  Opt.solve_spec ok price d one

end

theorem accepted (I : Type) [LinearOrder I] [Fintype I] (s L u t : ℕ) (ε : ℚ)
    (hs : 1 ≤ s) (hl : 2*(s:ℚ) ≤ 2^L) (hu : 2 ≤ ε * 2^u)
    (ht : 1 ≤ t) (tu : t ≤ u) :
    ∃ N : ℕ, 0 < N ∧ (N:ℚ) ≤ (2 * max 1 ((Fintype.card I:ℚ) / bias (plan s L u t)))^2 ∧
      ∃ centers : Fin N → Input I, ∀ f : Input I → Bool,
        (∃ T : DT I, T.run = f ∧ T.leaves ≤ s) →
        let r := (u - 1) / t + 1
        let p := plan s L u t
        let o := program s L u t centers f
        Fresh o blank ∧ depth o ≤ r*(L+u+12) ∧ o.leaves ≤ s^r ∧
        ((univ.filter fun x => f x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
        (∑ j ∈ range r, (learn p centers j f).leaves) ≤ r * s^r ∧
        ∀ F, entries p centers (rest f F) ≤ bound (Fintype.card I) L u t * s :=
  finite_fit I hs hl hu ht tu

end CheckFit

#print axioms CheckFit.phase
#print axioms CheckFit.sensitivity
#print axioms CheckFit.edge_estimate
#print axioms CheckFit.field
#print axioms CheckFit.fit
#print axioms CheckFit.optimizer
#print axioms CheckFit.accepted
