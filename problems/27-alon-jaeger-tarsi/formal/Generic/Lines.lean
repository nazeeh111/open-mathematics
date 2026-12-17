import Generic.LocalPaths

/-!
# Two-dimensional balancing from seven or eight moving lines
-/

namespace AJT.Weights.Path
open Finset Polynomial
noncomputable section
variable {n p h : ℕ} [NeZero p]

namespace Lines
def row (i : Fin 6) : Bool × Bool :=
  (decide (4 ≤ i.val),decide (2 ≤ i.val))

def arg (b : ZMod p) (l : Fin n → ZMod p) (i : Fin 6) (a : Fin n) : ZMod p :=
  l a * b + (if i.val % 2 = 0 then 0 else 1)

def M (z : ℝ) (b : ZMod p) (l : Fin n → ZMod p)
    (u : Fin n → Bool → ℝ) (i : Fin 6) (a : Fin n) :=
  (u a (row i).1 * u a (row i).2) * wave z (arg b l i a)

def T (i a : Fin n) : ℝ := if i=a then 1 else 0

def MB (c e : ℕ → ℤ) (b : ZMod p) (l : Fin n → ZMod p)
    (v : Fin n → Bool → ℤ) (i : Fin 6) (a : Fin n) : Box :=
  Box.mul (v a (row i).1 * v a (row i).2) (Box.approx c e (arg b l i a))

def TB (q : ℤ) (i a : Fin n) : Box := ⟨if i=a then 2*q else 0,0⟩

def check (q : ℤ) (c e : ℕ → ℤ) (b : ZMod p) (l : Fin n → ZMod p)
    (v : Fin n → Bool → ℤ) (W : Witness n 6) : Bool :=
  checkSystem q (MB c e b l v) (TB q) W

theorem at_integer (odd : p = 2*h+1) {q : ℤ} (hq : 0 < q)
    (z : ℝ) (c e : ℕ → ℤ) (good : ∀ i, i ≤ h → |(q : ℝ)*C z i - c i| ≤ e i)
    (b : ZMod p) (l : Fin n → ZMod p) (v : Fin n → Bool → ℤ) (W : Witness n 6)
    (ok : check q c e b l v W = true) :
    FullRows (M z b l (fun a i => v a i)) ∧ Feasible (M z b l (fun a i => v a i)) T := by
  apply AJT.Weights.Path.convert hq le_rfl (MB c e b l v) (TB q) W ok
  · intro i a
    simpa only [M,MB,Int.cast_mul] using
      (Box.trace odd z c e good (arg b l i a)).mul (v a (row i).1 * v a (row i).2)
  · intro i a
    by_cases h : i=a <;> simp [Box.fits,T,TB,h]

omit [NeZero p] in
lemma open_feasible (z : ℝ) (b : ZMod p) (l : Fin n → ZMod p)
    (u : Fin n → Bool → ℝ[X]) (x : ℝ)
    (ok : FullRows (M z b l (evalDir u x)) ∧ Feasible (M z b l (evalDir u x)) T) :
    Near x (fun y => Feasible (M z b l (evalDir u y)) T) := by
  let N (i : Fin 6) (a : Fin n) :=
    u a (row i).1 * u a (row i).2 * Polynomial.C (wave z (arg b l i a))
  let S (i a : Fin n) := Polynomial.C (T i a)
  have nval (y : ℝ) : rowsAt N y = M z b l (evalDir u y) := by
    funext i a
    simp [rowsAt,N,M,evalDir]
  have sval (y : ℝ) : rowsAt S y = T := by
    funext i a
    simp [rowsAt,S]
  have H := persistent N S x (by rw [nval]; exact ok.1)
    (by rw [nval,sval]; exact ok.2)
  simpa only [nval,sval] using H

lemma to_balanced [Fact p.Prime] (odd : p = 2*h+1) {z : ℝ} (eq : C z (h+1) = C z h)
    (b : ZMod p) (l : Fin n → ZMod p) (u : Fin n → Bool → ℝ)
    (ok : Feasible (M z b l u) T) : Balanced (wave z) l u b := by
  obtain ⟨w,hw,wp⟩ := ok
  refine ⟨w,u,?_,fun _ _ => Iff.rfl,?_⟩
  · intro a
    simpa [T,pairing,ite_mul] using wp a
  have sat (i : Fin 6) :
      (∑ a, w a * u a (row i).1 * u a (row i).2 * wave z (arg b l i a)) = 0 := by
    rw [← hw i]
    apply Fintype.sum_congr
    intro a
    unfold M
    ring
  intro i j t
  apply all_shifts odd eq (fun a => l a*b) (fun a => w a * u a i * u a j) _ _ t
  · cases i <;> cases j
    · exact sat 0
    · exact sat 2
    · simp_rw [mul_right_comm (w _) (u _ true) (u _ false)]
      exact sat 2
    · exact sat 4
  · cases i <;> cases j
    · exact sat 1
    · exact sat 3
    · simp_rw [mul_right_comm (w _) (u _ true) (u _ false)]
      exact sat 3
    · exact sat 5

end Lines
#print axioms Lines.to_balanced
end
end AJT.Weights.Path
