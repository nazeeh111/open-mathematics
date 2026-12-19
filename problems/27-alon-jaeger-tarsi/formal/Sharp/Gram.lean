import Generic.Neighbour

/-!
# Polynomial Schur complements near a positive diagonal matrix

During elimination no division by polynomials is needed. Each pivot
is strictly positive at the centre, hence on a shared interval.
-/

namespace AJT.Weights.Path.Sharp
open Finset Polynomial
noncomputable section

variable {D : Type} [Fintype D]

def GramOn (s : Finset D) (H : D → D → ℝ) : Prop :=
  ∃ w : D → ℝ, ∃ u : D → D → ℝ,
    (∀ i ∈ s, 0 < w i) ∧
    (∀ j ∈ s, ∀ k ∈ s, ∑ i ∈ s, w i * u i j * u i k = H j k) ∧
    (∀ f : D → ℝ, (∀ i ∈ s, ∑ j ∈ s, u i j * f j = 0) → ∀ j ∈ s, f j = 0)

omit [Fintype D] in
lemma extend [DecidableEq D] (s : Finset D) (a : D) (ha : a ∉ s)
    (H : D → D → ℝ) (sym : ∀ i j, H i j = H j i) (pos : 0 < H a a)
    (g : GramOn s (fun j k => H a a * H j k - H a j * H a k)) :
    GramOn (insert a s) H := by
  obtain ⟨w,u,wp,recon,span⟩ := g
  let v (i j : D) := if i=a then H a j else if j=a then 0 else u i j
  let z (i : D) := if i=a then (H a a)⁻¹ else (H a a)⁻¹ * w i
  refine ⟨z,v,?_,?_,?_⟩
  · intro i hi
    by_cases h : i=a
    · simpa [z,h] using pos
    rw [show z i = _ from if_neg h]
    exact mul_pos (inv_pos.mpr pos) (wp i ((mem_insert.mp hi).resolve_left h))
  · intro j hj k hk
    rw [sum_insert ha]
    have e (i : D) (hi : i ∈ s) : i ≠ a := fun b => ha (b ▸ hi)
    by_cases ja : j=a
    · subst j
      rw [sum_eq_zero (fun i hi => by simp [v,e i hi]),add_zero]
      simp [v,z,pos.ne']
    by_cases ka : k=a
    · subst k
      rw [sum_eq_zero (fun i hi => by simp [v,e i hi]),add_zero]
      simp only [v,z,if_true,sym j a]
      rw [mul_right_comm,inv_mul_cancel₀ pos.ne',one_mul]
    have m := recon j ((mem_insert.mp hj).resolve_left ja) k ((mem_insert.mp hk).resolve_left ka)
    dsimp only at m
    have sum : (∑ i ∈ s, z i * v i j * v i k) =
        (H a a)⁻¹ * (H a a * H j k - H a j * H a k) := by
      rw [← m,mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [v,z,if_neg (e i hi),if_neg ja,if_neg ka,mul_assoc]
    rw [sum]
    simp only [v,z,if_true,mul_assoc,mul_sub,← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
    ring
  intro f hf j hj
  have hs : ∀ k ∈ s, f k = 0 := by
    apply span
    intro i hi
    have ne : i ≠ a := fun b => ha (b ▸ hi)
    have m := hf i (mem_insert_of_mem hi)
    rw [sum_insert ha,show v i a = 0 by simp [v,ne],zero_mul,zero_add] at m
    rw [← m]
    apply sum_congr rfl
    intro k hk
    have nk : k ≠ a := fun b => ha (b ▸ hk)
    simp [v,ne,nk]
  rcases mem_insert.mp hj with eq|mem
  · subst j
    have m := hf a (mem_insert_self _ _)
    rw [sum_insert ha,sum_eq_zero (fun k hk => by rw [hs k hk,mul_zero]),add_zero] at m
    have nz : v a a ≠ 0 := by simpa [v] using pos.ne'
    exact (mul_eq_zero.mp m).resolve_left nz
  exact hs _ mem

omit [Fintype D] in
lemma near_gram {c : ℝ} (s : Finset D) (H : D → D → ℝ[X])
    (sym : ∀ x i j, (H i j).eval x = (H j i).eval x)
    (diag : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (H i j).eval c = 0)
    (pos : ∀ i ∈ s, 0 < (H i i).eval c) :
    Near c (fun x => GramOn s (fun i j => (H i j).eval x)) := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty =>
    apply Near.of_all
    intro x
    exact ⟨fun _ => 1, fun _ _ => 0, by simp⟩
  | @insert a s ha ih =>
    let P (i j : D) := H a a * H i j - H a i * H a j
    have p := pos a (mem_insert_self _ _)
    have off (i : D) (hi : i ∈ s) : (H a i).eval c = 0 :=
      diag a (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun e => ha (e.symm ▸ hi))
    have next : Near c (fun x => GramOn s (fun i j => (P i j).eval x)) := by
      apply ih
      · intro x i j
        simp only [P,eval_sub,eval_mul]
        rw [sym x i j,mul_comm ((H a i).eval x)]
      · intro i hi j hj ne
        simp [P,off i hi,diag i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ne]
      intro i hi
      simpa [P,off i hi] using mul_pos p (pos i (mem_insert_of_mem hi))
    apply (next.and (positive _ p)).imp
    rintro x ⟨q,r⟩
    apply extend s a ha _ (sym x) r
    simpa only [P,eval_sub,eval_mul] using q

variable [DecidableEq D]

def unitVec (i j : D) : ℝ := if i = j then 1 else 0

lemma basis_sound (v : D → ℝ) (f : (D → ℝ) →ₗ[ℝ] ℝ) :
    f v = ∑ i, v i * f (unitVec i) := by
  have he : v = ∑ i, v i • unitVec i := by
    funext j
    simp [sum_apply,unitVec,mul_ite]
  exact (congrArg f he).trans (by simp [map_sum])

lemma gram {H : D → D → ℝ} (g : GramOn univ H) :
    ∃ w : D → ℝ, ∃ u : D → D → ℝ,
      (∀ i, 0 < w i) ∧
      (∀ j k, ∑ i, w i * u i j * u i k = H j k) ∧
      ∀ f : (D → ℝ) →ₗ[ℝ] ℝ, (∀ i, f (unitVec i) = 0) ↔ (∀ i, f (u i) = 0) := by
  obtain ⟨w,u,p,b,d⟩ := g
  refine ⟨w,u,fun i => p i (mem_univ _),fun j k => b j (mem_univ _) k (mem_univ _),?_⟩
  intro f
  constructor
  · intro all i
    rw [basis_sound]
    simp [all]
  intro all i
  apply d (fun j => f (unitVec j)) _ i (mem_univ _)
  intro k _
  exact (basis_sound (u k) f).symm.trans (all k)

#print axioms gram
#print axioms near_gram
end
end AJT.Weights.Path.Sharp
