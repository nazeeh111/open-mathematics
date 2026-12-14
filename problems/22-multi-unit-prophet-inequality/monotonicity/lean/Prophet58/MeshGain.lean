import Prophet58.MeshAdvance
import Prophet58.MeshMin
import Prophet58.MeshPerturb
import Prophet58.MeshIdentity

/-! Quantitative comparison of neighboring Hill--Kertz parameters. -/

namespace Prophet58.Mesh
noncomputable section
open Set Real

variable {n i : ℕ} {a b t : ℝ}

theorem induction_bound (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 < a)
    (hf : 0 ≤ path a n n t) (hi : i+1 ≤ n) :
    ∃ P d, viable (size (n+1)*a) P n (i+1) ∧ HasDerivAt (path a n (i+1)) d t ∧
      factorMass n (i+1)*speed a (tilt a n i t)+credit n a (i+1)*P ≤ d := by
  induction i with
  | zero =>
    obtain ⟨d,v,b⟩ := start_credit h ht ha hf
    exact ⟨1,d,viable_start _ _,v,b⟩
  | succ i ih =>
    have e : i+1 < n := hi
    obtain ⟨P,d,hp,hd,hb⟩ := ih e.le
    have q := path_pos h ht ha hf e
    have u := path_le h ht ha.le (i+1)
    have p := viable_step h ht e (mul_pos (size_pos (by omega)) ha)
      (path_lower h ht ha hf e.le) u hp
    exact ⟨_,_,p,slope_at h ht hd q,
      gain_step h e ha hp.2.1 (rpow_pos_of_pos q _).le (recurring h ht ha hf e) hb⟩

def increase (n : ℕ) (a : ℝ) :=
  a^2*((n:ℝ)-1)^2/(exp 1*n*((n:ℝ)+1)^2)

theorem endpoint (h : 2 ≤ n) (a : ℝ) :
    increase n a = credit n a n * (((n:ℝ)-1)*(size (n+1)*a)/exp 1) := by
  have hn : (0:ℝ) < n := by linarith only [cast_two h]
  unfold increase credit benefit size
  rw [Nat.cast_succ]
  have := exp_pos 1
  field_simp
  ring

theorem increase_pos (h : 2 ≤ n) (ha : 0 < a) : 0 < increase n a := by
  have hn : (0:ℝ) < n := by linarith only [cast_two h]
  have hh : (0:ℝ) < n-1 := by linarith only [cast_two h]
  unfold increase
  positivity

theorem end_credit (h : 2 ≤ n) (ht : t ∈ Icc 0 (size (n+1))) (ha : 0 < a)
    (hf : 0 ≤ path a n n t) :
    ∃ d, HasDerivAt (path a n n) d t ∧ increase n a ≤ d := by
  obtain ⟨P,d,p,g,u⟩ := induction_bound h ht ha hf (by omega : n-1+1 ≤ n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at p g u
  have hn : (0:ℝ) < n := by linarith only [cast_two h]
  have e : factorMass n n = 0 := by rw [factorMass,size,mul_div_cancel₀ _ hn.ne',sub_self]
  rw [e,zero_mul,zero_add] at u
  have b := mul_pos (size_pos (show 2 ≤ n+1 by omega)) ha
  have hd : 0 ≤ credit n a n := by
    have f : (0:ℝ) ≤ n-1 := by linarith only [cast_two h]
    have w : 0 ≤ 2*(n:ℝ)-n := by linarith only [hn]
    unfold credit benefit
    positivity
  rw [endpoint h a]
  exact ⟨d,g,(mul_le_mul_of_nonneg_left (viable_end h b p) hd).trans u⟩

theorem terminal (A : Boundary n a) :
    increase n a * size (n+1) ≤ orbit a (size (n+1)) (n+1) := by
  have z := A.hn
  rw [← path_end z]
  refine guard (increase_pos z A.positive) (size_pos (by omega))
    (path_cont z a n) ?_ (fun _ ht => end_credit z ht A.positive)
  rw [path_start,A.zero]

theorem gap (A : Boundary n a) (B : Boundary (n+1) b) :
    a^2*((n:ℝ)-1)^2/(exp 1*n*((n:ℝ)+1)^3) ≤ b-a := by
  have h := (terminal A).trans (boundary_shift B A.positive (A.strict B).le)
  have e : increase n a * size (n+1) =
      a^2*((n:ℝ)-1)^2/(exp 1*n*((n:ℝ)+1)^3) := by
    rw [increase,size,Nat.cast_succ,div_mul_div_comm,mul_one]
    congr 1
    ring
  rwa [e] at h

end
end Prophet58.Mesh
