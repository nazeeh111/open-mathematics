import Direct.AnchorOutput
import Direct.AnchorAll
import Direct.AnchorExample

/-! Independent statements about uniform random shifts and ordinary trees. -/

open Finset UniformBarrier Direct.Band Direct.Anchor Direct.Anchor.Hunt
open scoped Classical
noncomputable section
namespace CheckAnchors

theorem example26 :
    ∃ (t : DT (Fin 26)) (p : Input (Fin 26) → Finset (Fin 26)),
      t.leaves = 27 ∧ (∀ a, (p a).card = 5) ∧
        (t.leaves:ℚ) / 2^20 < ratMass (fun w => difficult t 21 w.1 w.2 (p w.1)) :=
  counterexample

variable {I : Type} [DecidableEq I] [Fintype I]

theorem count (S : Finset I) (a b : Input I) (d : ℕ) :
    (cone S a b d).card * 4^S.card = (trials I)^2 *
      (∑ j ∈ range (S.card + 1), S.card.choose j * (if d ≤ j then 2^j else 0)) :=
  cone_size S a b d

theorem care (t : DT I) (d : ℕ) :
    ratMass (fun w : sample I => ∃ E, difficult t d w.1 w.2 E) ≤
      ∑ p ∈ paths t, tailAt p.1.card d :=
  adaptive t d

theorem all_fields (K : Type) [Field K] (t : DT I) (d : ℕ) :
    ratMass (off K t d) ≤ (t.leaves : ℚ) * (2/3:ℚ)^d :=
  truncate_exp K t d

theorem alone (t : DT I) (p : Pattern I) (d : ℕ) (w : sample I)
    (h : isolated t p d w) :
    ∀ (K : Type) [Field K], low d (lifted K t w.2) (full w.1) ≠
      lifted K t w.2 (full w.1) :=
  fun K _ => isolated_wrong K h

omit [Fintype I] in
theorem adaptive_success (t : DT I) (pr : privateBits t) (ok : zeros t)
    (a : Input I) (d : ℕ) :
    ∃ q : DT I, fresh q ∧ footprint q ⊆ footprint t ∧
      ∀ y z, followsOne t a y z d → difficult t d a y (q.tested y) :=
  achieve pr ok a d

theorem horizon (K : Type) [Field K] (t : DT I) (d n : ℕ) (a : Input I) :
    within n (trained K t d n a) := train_depth K t d n a

theorem small_list (K : Type) [Field K] (t : DT I) (d : ℕ) :
    ∑ a : Input I, (small d (lifted K t a)).card ≤ t.leaves * (trials I * 2^d) :=
  sparse K t d

theorem upper_jump (K : Type) [Field K] (t : DT I) (d : ℕ) :
    ratMass (fun w : sample I => ∃ U : Finset I, 6*d ≤ U.card ∧
      (U \ full w.1).card ≤ d ∧ cf (lifted K t w.2) U ≠ 0) ≤
    (t.leaves : ℚ)*(2/3:ℚ)^d :=
  danger_mass K t d

theorem coin (t : DT I) (fr : fresh t) (n k : ℕ) :
    cnt (scarce n k t) ≤ trials I * toss n k := scarce_bound fr n k

theorem accepted (K : Type) [Field K] (t : DT I) (d n m k : ℕ)
    (R : ℚ) (pos : 0 < R) (deg : 0 < d) (quota : (d-1)^k * m < d^k) :
    cnt (fun a => (m : ℚ)+1 ≤ ((start d (lifted K t a)).card : ℚ) ∨
       R < risk t (trained K t d n a)) / trials I ≤
      (t.leaves : ℚ) * 2^(d-1) / (m+1:ℚ) +
      (3 * (t.leaves : ℚ) * (2/3:ℚ)^d + toss n k) / R :=
  failure K t d n m k R pos deg quota

theorem certified (K : Type) [Field K] (t : DT I) (s d n m k : ℕ)
    (e : ℚ) (pos : 0 < e) (deg : 0 < d) (budget : t.leaves ≤ s)
    (sp : 1 ≤ s)
    (first : (s:ℚ)*(2/3)^d ≤ e/4096) (second : toss n k ≤ (2/3:ℚ)^d)
    (list : s*2^(d-1)*1024 ≤ m+1) (quota : (d-1)^k*m < d^k) :
    (∀ a, within n (trained K t d n a)) ∧
    cnt (fun a => (m:ℚ)+1 ≤ ((start d (lifted K t a)).card : ℚ) ∨
        e/8 < risk t (trained K t d n a)) / trials I ≤ 1/64 :=
  Hunt.result K t s d n m k e pos deg budget sp first second list quota

theorem reads_low (K : Type) [Field K] (f g : Map I K) (d n : ℕ) (a : Input I)
    (h : ∀ U : Finset I, U.card < 6*d → cf f U = cf g U) :
    relabel a (plan d n (low (6*d) f) ∅ (start d f)) =
    relabel a (plan d n (low (6*d) g) ∅ (start d g)) :=
  sufficient n a h

#print axioms accepted
#print axioms certified
#print axioms reads_low
#print axioms example26
#print axioms count
#print axioms care
#print axioms all_fields
#print axioms adaptive_success
#print axioms alone
#print axioms horizon
#print axioms small_list
#print axioms upper_jump
#print axioms coin

end CheckAnchors
