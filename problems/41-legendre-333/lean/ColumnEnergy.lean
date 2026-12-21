import ColumnAlgebra
import Nine

/-! The small energy argument for column recovery. -/
namespace Legendre.Col
open Finset
noncomputable section
set_option maxHeartbeats 1600000

abbrev P := project Nine.ρ

def en {G : Type} [Fintype G] (u : G → ℤ) := ∑ i, (u i)^2

theorem en_nn {G : Type} [Fintype G] (u : G → ℤ) : 0 ≤ en u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem en_zero {G : Type} [Fintype G] {u : G → ℤ} (h : en u ≤ 0) : u = 0 := by
  funext i
  change u i = 0
  have a : (u i)^2 ≤ en u :=
    single_le_sum (f:=fun k => (u k)^2) (fun k _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg (u i)]

theorem en_corr {G : Type} [Fintype G] [AddCommGroup G] (u : G → ℤ) : corr u 0 = en u := by
  simp [corr,en,sq]

theorem proj_energy (u : W) : en (P u) ≤ 3 * en u := by
  have bound (a b c : ℤ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  unfold en P
  rw [sum3,Nine.sum9]
  simp only [Nine.column0,Nine.column1,Nine.column2]
  linarith only [bound (u 0) (u 3) (u 6), bound (u 1) (u 4) (u 7),
                 bound (u 2) (u 5) (u 8)]

theorem energy_equalities {f l u v : W}
    (h : ∀ s, corr f s + corr l s =
    668*(corr u s+corr v s)-74*((∑ i, u i)^2+(∑ i, v i)^2)) :
    en f + en l = 668*(en u+en v) - 74*((∑ i, u i)^2+(∑ i, v i)^2) ∧
    en (P f) + en (P l) =
      668*(en (P u)+en (P v)) - 222*((∑ i, u i)^2+(∑ i, v i)^2) := by
  refine ⟨by simpa only [en_corr] using h 0, ?_⟩
  simp only [P,← en_corr,project_corr,Nine.column0]
  linarith only [h 0,h 3,h 6]

def Tri (u : W) := ∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1

theorem tri_en {u : W} (h : Tri u) :
    en u ≤ 9 ∧ (en u - ∑ i, u i) % 2 = 0 := by
  constructor
  · have a : en u ≤ ∑ _ : C, (1 : ℤ) := by
      refine sum_le_sum fun i _ => ?_
      rcases h i with e|e|e <;> simp [e]
    simpa [C,ZMod.card] using a
  · have a : 2 ∣ (en u - ∑ i, u i) := by
      rw [en,← sum_sub_distrib]
      refine dvd_sum fun i _ => ?_
      rcases h i with e|e|e <;> rw [e] <;> decide
    omega

theorem tri_full {u : W} (h : Tri u) (hu : en u = 9) :
    3 ≤ en (P u) ∧ en (P u) % 8 = 3 := by
  have full (i : C) : u i = -1 ∨ u i = 1 := by
    rcases h i with w|w|w
    · exact Or.inl w
    · have a : en u < ∑ _ : C, (1 : ℤ) := by
        refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _, by simp [w]⟩
        rcases h j with e|e|e <;> simp [e]
      simp [hu,C,ZMod.card] at a
    · exact Or.inr w
  have cols (i j k : C) :
      (u i+u j+u k)^2=1 ∨ (u i+u j+u k)^2=9 := by
    rcases full i with hi|hi <;> rcases full j with hj|hj <;>
      rcases full k with hk|hk <;> rw [hi,hj,hk] <;> decide
  unfold en P
  rw [sum3]
  simp only [Nine.column0,Nine.column1,Nine.column2]
  have t0 := cols 0 3 6
  have t1 := cols 1 4 7
  have t2 := cols 2 5 8
  omega

def edge {G : Type} [DecidableEq G] (a b i : G) : ℤ :=
  (if i=a then 74 else 0) - (if i=b then 74 else 0)

theorem edge_dot {G : Type} [DecidableEq G] [Fintype G] (a b : G) (x : G → ℤ) :
    ∑ i, edge a b i*x i = 74*x a-74*x b := by
  simp [edge,sub_mul,ite_mul,sum_sub_distrib]

theorem edge_en {G : Type} [DecidableEq G] [Fintype G] {a b : G} (h : a≠b) :
    en (edge a b) = 10952 := by
  simp only [en,sq,edge_dot]
  simp [edge,h,Ne.symm h]

theorem proj_edge (a b : C) : P (edge a b) = edge (Nine.ρ a) (Nine.ρ b) := by
  funext t
  unfold P project edge
  have E (i k : C) : (if Nine.ρ i=t then (if i=k then (74:ℤ) else 0) else 0) =
      (if i=k then (if t=Nine.ρ k then 74 else 0) else 0) := by
    by_cases e : i=k
    · subst i; simp [eq_comm]
    simp [e]
  have sub (i : C) (u v : ℤ) : (if Nine.ρ i=t then u-v else 0) =
      (if Nine.ρ i=t then u else 0)-(if Nine.ρ i=t then v else 0) := by
    split <;> simp
  simp only [sub, sum_sub_distrib,E,sum_ite_eq',mem_univ,if_true]

private theorem pos {f : W} (h : ∑ i, f i = 0) (hn : f≠0) : ∃ i, 0 < f i := by
  by_contra! h0
  apply hn
  funext i
  change f i = 0
  by_contra ne
  have g : ∑ j, f j < ∑ _ : C, (0:ℤ) :=
    sum_lt_sum (fun j _ => h0 j) ⟨i,mem_univ _, lt_of_le_of_ne (h0 i) ne⟩
  simp [h] at g

theorem shape {f : W} (h : ∑ i, f i = 0) (d : ∀ i, 74 ∣ f i)
    (hn : f≠0) (m : en f ≤ 12024) :
    en f = 10952 ∧ (en (P f) = 0 ∨ en (P f) = 10952) := by
  obtain ⟨a,p⟩ := pos h hn
  obtain ⟨b,t⟩ := pos (f:=-f) (by simp [h]) (by simpa using hn)
  simp only [Pi.neg_apply] at t
  have j : a≠b := fun w => by rw [w] at p; omega
  have diff : 74*f a - 74*f b ≥ 10952 := by
    have da := d a
    have db := d b
    omega
  have r : en (f - edge a b) = en f + en (edge a b) - 2*(74*f a - 74*f b) := by
    rw [← edge_dot a b f]
    simp only [en,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [edge_en j] at r
  have ne (i : C) : (f i-edge a b i)^2 ≤ en (f-edge a b) :=
    single_le_sum (f:=fun k => (f k-edge a b k)^2) (fun k _ => sq_nonneg _) (mem_univ i)
  have q : f = edge a b := by
    funext i
    have dd : 74 ∣ f i - edge a b i := dvd_sub (d i) (by unfold edge; split_ifs <;> decide)
    have lo := ne i
    by_contra bad
    have big : f i - edge a b i ≥ 74 ∨ f i - edge a b i ≤ -74 := by omega
    rcases big with w|w <;> nlinarith
  rw [q,edge_en j,proj_edge]
  by_cases z : Nine.ρ a=Nine.ρ b
  · simp [z,en,edge]
  · exact ⟨rfl, Or.inr (edge_en z)⟩

theorem no_edge {f l u v : W} (hu : Tri u) (hv : Tri v)
    (hs : (∑ i, u i)+(∑ i, v i) = 0)
    (hz : ∑ i, f i = 0) (hd : ∀ i, 74 ∣ f i)
    (h : ∀ s, corr f s + corr l s =
      668*(corr u s+corr v s)-74*((∑ i, u i)^2+(∑ i, v i)^2)) :
    f = 0 ∧ en l ≤ 12024 := by
  obtain ⟨r,q⟩ := energy_equalities h
  obtain ⟨b,d⟩ := tri_en hu
  obtain ⟨c,g⟩ := tri_en hv
  have z := en_nn l
  have w := en_nn f
  have a := sq_nonneg (∑ i, u i)
  have k := sq_nonneg (∑ i, v i)
  refine ⟨?_, by omega⟩
  by_contra m
  obtain ⟨el,pe⟩ := shape hz hd m (by omega)
  have nine : en u = 9 ∧ en v = 9 := by omega
  obtain ⟨a₁,a₂⟩ := tri_full hu nine.1
  obtain ⟨b₁,b₂⟩ := tri_full hv nine.2
  have low : 2 ≤ (∑ i, u i)^2 + (∑ i, v i)^2 := by
    have r1 : (∑ i, u i) ≤ -1 ∨ (∑ i, u i) ≥ 1 := by omega
    rw [show (∑ i, v i) = -(∑ i, u i) by omega]
    rcases r1 with t|t <;> nlinarith only [t]
  have eq := proj_energy l
  have nq := en_nn (P l)
  omega

end
end Legendre.Col
