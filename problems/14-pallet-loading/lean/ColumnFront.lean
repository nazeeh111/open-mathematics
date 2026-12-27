import Blocks

/-! Packing below a function on columns. The only two operations fill
a flat part with a grid or leave a specified number of cells vacant. -/

namespace PalletLoading.Staggered
open Grids Blocks Finset

variable {W H a b x y z h c n : ℕ} {f g : ℕ → ℕ}

def area (W : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range W, f i

def Front (W a b : ℕ) (f : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ L : List (Part a b),
    L.Pairwise (fun p q => Apart p.rect q.rect) ∧
    (∀ p ∈ L, p.rect.x + p.rect.w ≤ W ∧
      0 < p.rect.w ∧ ∀ i, p.rect.x ≤ i → i < p.rect.x + p.rect.w →
        p.rect.y + p.rect.h ≤ f i) ∧
    (L.map Part.count).sum * (a*b) + c = area W f

theorem empty : Front W a b (fun _ => 0) 0 :=
  ⟨[], by simp [area]⟩

theorem Front.change (p : Front W a b f c)
    (eq : ∀ i, i < W → f i = g i) : Front W a b g c := by
  obtain ⟨L,s,r,u⟩ := p
  refine ⟨L,s,?_,?_⟩
  · intro z hz
    obtain ⟨right,pos,lower⟩ := r _ hz
    refine ⟨right,pos,?_⟩
    intro i lo hi
    rw [← eq i (by omega)]
    exact lower i lo hi
  · rw [u]
    exact sum_congr rfl (fun i hi => eq i (mem_range.mp hi))

theorem Front.tight (p : Front W a b (fun _ => H) c)
    (ap : 0 < a) (bp : 0 < b) (small : c < a*b) :
    RealPacks W H a b n ↔ n ≤ W*H/(a*b) := by
  obtain ⟨L,s,r,u⟩ := p
  simp [area] at u
  have ok : Valid W H L := by
    refine ⟨?_,s⟩
    intro z hz
    obtain ⟨right,pos,lower⟩ := r _ hz
    exact ⟨right,lower _ (le_refl _) (by omega)⟩
  have t : W*H < ((L.map Part.count).sum+1)*(a*b) := by
    rw [Nat.succ_mul]
    omega
  rw [criterion _ ok ap bp t]
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos ap bp)]
  constructor
  · intro le
    exact le_trans (Nat.mul_le_mul_right _ le) (by omega)
  · intro le
    by_contra! bad
    have z := Nat.mul_le_mul_right (a*b) (Nat.succ_le_of_lt bad)
    exact (not_le_of_gt t) (le_trans z le)

/-- A flat interval of the old boundary is raised by h. -/
structure Raise (W : ℕ) (f g : ℕ → ℕ) (x z y h : ℕ) : Prop where
  le : x ≤ z
  right : z ≤ W
  step : ∀ i, i < W → x ≤ i → i < z → f i = y ∧ g i = y+h
  rest : ∀ i, i < W → (i < x ∨ z ≤ i) → g i = f i

theorem Raise.mono (r : Raise W f g x z y h) (i : ℕ) (hi : i < W) :
    f i ≤ g i := by
  by_cases q : i < x ∨ z ≤ i
  · rw [r.rest i hi q]
  obtain ⟨l,t⟩ := r.step i hi (by omega) (by omega)
  omega

theorem Raise.mass (r : Raise W f g x z y h) :
    area W g = area W f + (z-x)*h := by
  have q : (range W).filter (fun i => x ≤ i ∧ i < z) = Ico x z := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    have u := r.right
    omega
  calc
    area W g = ∑ i ∈ range W, (f i + if x ≤ i ∧ i < z then h else 0) := by
      apply sum_congr rfl
      intro i hi
      have hw := mem_range.mp hi
      split_ifs with u
      · obtain ⟨l,t⟩ := r.step i hw u.1 u.2
        omega
      · rw [r.rest i hw (by omega),add_zero]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,q,sum_const,Nat.card_Ico,smul_eq_mul]
      rfl

theorem Front.gap (p : Front W a b f c) (r : Raise W f g x z y 1) :
    Front W a b g (c+(z-x)) := by
  obtain ⟨L,s,m,w⟩ := p
  refine ⟨L,s,?_,?_⟩
  · intro j hj
    obtain ⟨u,v,t⟩ := m _ hj
    exact ⟨u,v,fun i l h => le_trans (t _ l h) (r.mono i (by omega))⟩
  · rw [← Nat.add_assoc,w,r.mass,mul_one]

private theorem newPart {w : ℕ}
    (al : (a ∣ w ∧ b ∣ h) ∨ (b ∣ w ∧ a ∣ h)) (x y : ℕ) :
    ∃ p : Part a b, p.rect = ⟨x,y,w,h⟩ ∧ p.count*(a*b) = w*h := by
  have dv : a*b ∣ w*h := by
    rcases al with v|v
    · exact mul_dvd_mul v.1 v.2
    · rw [Nat.mul_comm a b]
      exact mul_dvd_mul v.1 v.2
  obtain ⟨u,hu⟩ := dv
  have fill := one (a:=a) (b:=b) (W:=w) (H:=h) ⟨0,0,w,h⟩ al (by simp [Within])
  dsimp only at fill
  have hv : u*(a*b)=w*h := by rw [Nat.mul_comm u,← hu]
  rw [← hv] at fill
  exact ⟨⟨⟨x,y,w,h⟩,u,⟨1,fill⟩⟩,rfl,hv⟩

theorem Front.grid (p : Front W a b f c) (r : Raise W f g x z y h)
    (al : (a ∣ z-x ∧ b ∣ h) ∨ (b ∣ z-x ∧ a ∣ h)) :
    Front W a b g c := by
  have l := r.le
  have v := r.right
  by_cases eq : x=z
  · exact p.change (fun i hi => (r.rest i hi (by omega)).symm)
  obtain ⟨q,hq,sq⟩ := newPart al x y
  obtain ⟨L,s,m,t⟩ := p
  refine ⟨q::L,?_,?_,?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_,s⟩
    intro j hj
    obtain ⟨u,w,d⟩ := m _ hj
    simp only [Apart,hq]
    by_cases dis : z ≤ j.rect.x ∨ j.rect.x+j.rect.w ≤ x
    · omega
    let i := max x j.rect.x
    have il : x ≤ i := le_max_left _ _
    have ij : j.rect.x ≤ i := le_max_right _ _
    have ir : i < z := max_lt (by omega) (by omega)
    have it : i < j.rect.x+j.rect.w := max_lt (by omega) (by omega)
    have btm := (r.step i (by omega) il ir).1
    have hi := d i ij it
    omega
  · intro j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j
      simp only [hq]
      refine ⟨by omega,by omega,?_⟩
      intro i lo hi
      exact le_of_eq (r.step i (by omega) lo (by omega)).2.symm
    · obtain ⟨u,w,d⟩ := m _ e
      exact ⟨u,w,fun i lo hi => le_trans (d _ lo hi) (r.mono i (by omega))⟩
  · simp only [List.map_cons,List.sum_cons,Nat.add_mul,sq,r.mass]
    omega

#print axioms Front.grid
#print axioms Front.tight

end PalletLoading.Staggered
