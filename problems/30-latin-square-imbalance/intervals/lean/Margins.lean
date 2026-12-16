import Round

/-!
# Packet counts with a different set of users at every class

The row/column totals of a slot are encoded by an incidence matrix.
Entries can be zero, as needed for changes in the membership of bundles.
-/
namespace Balance.Groups
open Finset

variable {n w P T : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma halves (w u v e : ℕ) (ho : w%2=1) (h : w*u + 2*e = w*v) :
    ∃ r, e=w*r ∧ u+2*r=v := by
  have hw : 0 < w := by omega
  have hu : u ≤ v := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h.le) hw
  have z : u%2=v%2 := by
    have hh : (w*u + 2*e)%2=(w*v)%2 := congrArg (·%2) h
    rw [Nat.add_mod,Nat.mul_mod w,Nat.mul_mod 2,Nat.mul_mod w,ho] at hh
    omega
  let r := (v-u)/2
  have hr : u+2*r=v := by unfold r; omega
  exact ⟨r,by nlinarith [congrArg (w * ·) hr],hr⟩

private lemma cell_round (hw : 0 < w) (hp : w ≤ 10*P) (ht : w ≤ 10*T)
    (eq : 2*P + 3*T = w) (ho : w%2=1) (b : ℕ) (hb : b = 0 ∨ 100 ≤ b) :
    ∃ a e : ℕ, e < w ∧ a%2=b%2 ∧ w*a+2*e=T*b ∧
      (b=0 → a=0 ∧ e=0) ∧ (b≠0 → 3*(a+2)≤b) := by
  rcases hb with h|h
  · subst b
    exact ⟨0,0,hw,rfl,by simp,by simp,by simp⟩
  · obtain ⟨a,e,h1,h2,h3,h4⟩ := round_count hw hp ht eq ho (by omega) b h
    exact ⟨a,e,h1,h2,h4,by omega,fun _ => h3⟩

def Margins (c : Fin n → ι) (a : Fin n → ι → ℕ) (w P T : ℕ) : Prop :=
  ∃ x y : Fin n → ι → ℕ,
    (∀ i, ∑ j, x i j = P) ∧ (∀ i, ∑ j, y i j = T) ∧
    (∀ j, ∑ i, x i j = P * size c j) ∧ (∀ j, ∑ i, y i j = T * size c j) ∧
    (∀ i j, 2*x i j + 3*y i j = a i j) ∧ 2*P+3*T=w

theorem odd_margins (c : Fin n → ι) (a : Fin n → ι → ℕ)
    (rows : ∀ i, ∑ j, a i j = w) (cols : ∀ j, ∑ i, a i j = w * size c j)
    (cells : ∀ i j, a i j=0 ∨ 100 ≤ a i j)
    (hp : w ≤ 10*P) (ht : w ≤ 10*T) (eq : 2*P+3*T=w) (ho : w%2=1) :
    Margins c a w P T := by
  have hw : 0 < w := by omega
  choose b e he using fun i j => cell_round hw hp ht eq ho _ (cells i j)
  have h1 (i) : w*(∑ j, b i j)+2*(∑ j, e i j)=w*T := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    rw [sum_congr rfl (fun j _ => (he i j).2.2.1),← mul_sum,rows,mul_comm]
  have h2 (j) : w*(∑ i, b i j)+2*(∑ i, e i j)=w*(T*size c j) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    rw [sum_congr rfl (fun i _ => (he i j).2.2.1),← mul_sum,cols]
    ring
  choose r hr using fun i => halves _ _ _ _ ho (h1 i)
  choose s hs using fun j => halves _ _ _ _ ho (h2 j)
  obtain ⟨z,hz,h0,_,rz,sz⟩ := bipartite_round e r s hw (fun i j => (he i j).1.le)
    (fun i => (hr i).1) (fun j => (hs j).1)
  let y (i j) := b i j + 2*z i j
  let x (i j) := (a i j-3*y i j)/2
  have W (i j) : 2*x i j + 3*y i j = a i j := by
    obtain ⟨_,par,_,low,up⟩ := he i j
    unfold x y
    by_cases ha : a i j = 0
    · have h00 := low ha
      have := h0 i j h00.2
      omega
    · have := up ha
      have := hz i j
      omega
  have ry (i) : ∑ j, y i j=T := by
    simp only [y,sum_add_distrib,← mul_sum,rz]
    exact (hr i).2
  have cy (j) : ∑ i, y i j=T*size c j := by
    simp only [y,sum_add_distrib,← mul_sum,sz]
    exact (hs j).2
  refine ⟨x,y,?_,ry,?_,cy,W,eq⟩
  · intro i
    have f := sum_congr (rfl : (univ : Finset ι) = univ) (fun j _ => W i j)
    rw [sum_add_distrib,← mul_sum,← mul_sum,ry,rows] at f
    omega
  · intro j
    have f := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => W i j)
    rw [sum_add_distrib,← mul_sum,← mul_sum,cy,cols] at f
    nlinarith [congrArg (· * size c j) eq]

theorem even_margins (c : Fin n → ι) (a : Fin n → ι → ℕ)
    (rows : ∀ i, ∑ j, a i j = 2*P) (cols : ∀ j, ∑ i, a i j = (2*P)*size c j)
    (even : ∀ i j, a i j%2=0) : Margins c a (2*P) P 0 := by
  let x (i j) := a i j / 2
  have e (i j) : 2*x i j = a i j := by unfold x; have := even i j; omega
  refine ⟨x,fun _ _ => 0,?_,by simp,?_,by simp,by simp [e],by simp⟩
  · intro i
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [mul_sum]
    simp_rw [e]
    exact rows i
  · intro j
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [mul_sum]
    simp_rw [e]
    rw [cols,mul_assoc]

end Balance.Groups
