import Generic.PathFrame
import Generic.Cholesky

/-!
# The thirteen directions in four dimensions at 11
-/

noncomputable section
namespace AJT.Weights.Path.Paired
open Finset Polynomial

abbrev Slot := Fin 3 ⊕ (Fin 5 × Bool)
abbrev Space := Fin 3 ⊕ Unit

def sign {R : Type} [Ring R] (b : Bool) : R := if b then -1 else 1

def label : Slot → ZMod 11 :=
  Sum.elim (fun _ => 0) (fun a => if a.2 then -(↑(a.1.val+1)) else (↑(a.1.val+1)))

def embed (u : Fin 3 → ℝ) : Space → ℝ := Sum.elim u (fun _ => 0)
def basis (i : Fin 3) := embed (fun j => if i=j then 1 else 0)

def direction {R : Type} [CommRing R] (u : Fin 5 → Fin 3 → R)
    (a : Fin 5 × Bool) : Space → R := Sum.elim (u a.1) (fun _ => sign a.2)

def dirs (u : Fin 5 → Fin 3 → ℝ) : Slot → Space → ℝ :=
  Sum.elim basis (direction u)

def path (u : Fin 5 → Fin 3 → ℝ[X]) : Slot → Space → ℝ[X] :=
  Sum.elim (fun i j => Polynomial.C (basis i j)) (direction u)

lemma at_path (u : Fin 5 → Fin 3 → ℝ[X]) (x : ℝ) :
    evalDir (path u) x = dirs (evalDir u x) := by
  funext a i
  rcases a with a|⟨a,b⟩
  · simp [evalDir,path,dirs]
  rcases i with i|i
  · rfl
  cases b <;> simp [evalDir,path,dirs,direction,sign]

lemma degree_path (u : Fin 5 → Fin 3 → ℝ[X])
    (deg : ∀ a i, (u a i).natDegree ≤ 5) (a : Slot) (i : Space) :
    (path u a i).natDegree ≤ 5 := by
  rcases a with a|⟨a,b⟩
  · simp [path]
  rcases i with i|i
  · exact deg a i
  cases b <;> simp [path,direction,sign]

lemma full (u : Fin 5 → Fin 3 → ℝ) : Dual (dirs u) := by
  let inv : Slot → Space → ℝ :=
    Sum.elim basis (fun a => Sum.elim (fun _ => 0)
      (fun _ => if a.1=0 then sign a.2 / 2 else 0))
  refine ⟨inv,?_⟩
  rintro (i|i) (j|j)
  · simp [dirs,inv,basis,embed,Fintype.sum_sum_type,ite_mul]
    by_cases h : i=j
    · simp [h]
    simp [h,Ne.symm h]
  · simp [dirs,inv,basis,embed,direction,Fintype.sum_sum_type]
  · simp [dirs,inv,basis,embed,direction,sign,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,ite_mul]
    ring
  · cases i
    cases j
    norm_num [dirs,inv,basis,embed,direction,sign,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,ite_mul,Fin.sum_univ_succ]

def changed (u : Fin 5 → Fin 3 → ℝ) (b c d : ℝ) : Slot → Space → ℝ :=
  Sum.elim (fun a => embed (tri b c d a)) (direction u)

lemma same (u : Fin 5 → Fin 3 → ℝ) (b c d : ℝ) :
    Same label (dirs u) (changed u b c d) := by
  intro f a
  have v0 : embed (tri b c d 0) = basis 0 + b • basis 1 + c • basis 2 := by
    funext i
    rcases i with i|i
    · fin_cases i <;> simp [basis,embed,tri]
    simp [basis,embed]
  have v1 : embed (tri b c d 1) = basis 1 + d • basis 2 := by
    funext i
    rcases i with i|i
    · fin_cases i <;> simp [basis,embed,tri]
    simp [basis,embed]
  have v2 : embed (tri b c d 2) = basis 2 := by
    funext i
    rcases i with i|i
    · fin_cases i <;> simp [basis,embed,tri]
    rfl
  suffices lemma0 : (∀ i : Fin 3, f (basis i) = 0) ↔
      (∀ i : Fin 3, f (embed (tri b c d i)) = 0) by
    constructor
    · rintro ⟨i|i,e,t⟩
      · by_contra! no
        exact t (lemma0.mpr (fun j => no (.inl j) e) i)
      exact ⟨.inr i,e,t⟩
    rintro ⟨i|i,e,t⟩
    · by_contra! no
      exact t (lemma0.mp (fun j => no (.inl j) e) i)
    exact ⟨.inr i,e,t⟩
  constructor
  · intro h i
    fin_cases i <;> simp [v0,v1,v2,h]
  intro h i
  have h2 : f (basis 2) = 0 := by simpa only [v2] using h 2
  have h1 : f (basis 1) = 0 := by simpa [v1,h2] using h 1
  have h0 : f (basis 0) = 0 := by simpa [v0,h1,h2] using h 0
  fin_cases i <;> assumption

#print axioms full
#print axioms same
end AJT.Weights.Path.Paired
