import TripleMoments

/-!
Exact lag equations above a length-111 projection.
The representative used for the second triple is the first one plus
the full lag. This absorbs the carry and permits any section r.
-/

namespace Legendre.LiftCounts

open Finset
open TripleMoments (tr shift level depth actual fiber)

abbrev I := ZMod 333
abbrev P := ZMod 111
abbrev T := ZMod 3
set_option maxHeartbeats 4000000

def mixedWeight (a b : ℤ) : ℤ :=
  if a*b = 1 ∨ a*b = -1 then a*b else 0

def hit (p q : T) (w : ℤ) : ℤ := if p=q then w else 0

/-- Exact identity for the three comparisons above one site. -/
theorem triple_identity {a b c x y z : ℤ}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hz : z=1 ∨ z= -1) :
    let m := mixedWeight (tr a b c) (tr x y z)
    3*(a*x+b*y+c*z) = tr a b c * tr x y z +
      4*(3*hit (shift a b c) (shift x y z) m - m) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    decide

def weight (x : I → ℤ) (s i : I) : ℤ :=
  mixedWeight (level x i) (level x (i+s))

def aligned (x : I → ℤ) (s i : I) : ℤ :=
  hit (depth x i) (depth x (i+s)) (weight x s i)

def total (x : I → ℤ) (r : P → I) (s : I) : ℤ :=
  ∑ j, weight x s (r j)

def count (x : I → ℤ) (r : P → I) (s : I) : ℤ :=
  ∑ j, aligned x s (r j)

theorem site {x : I → ℤ} (h : ∀ i, x i=1 ∨ x i= -1) (s i : I) :
    3*actual x s (p111 i) = level x i * level x (i+s) +
      4*(3*aligned x s i - weight x s i) := by
  simp only [actual,aligned,weight,depth,level,fiber,add_right_comm i 111 s,
    add_right_comm i 222 s]
  exact triple_identity (h i) (h (i+111)) (h (i+222)) (h (i+s))
    (h (i+s+111)) (h (i+s+222))

theorem formula {x : I → ℤ} (h : ∀ i, x i=1 ∨ x i= -1)
    {r : P → I} (hr : ∀ j, p111 (r j)=j) (s : I) :
    3*corr x s = corr (project p111 x) (p111 s) +
      4*(3*count x r s - total x r s) := by
  have f := Finset.sum_congr (show (univ : Finset P) = univ from rfl)
    (fun j _ => site h s (r j))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,level,map_add,hr] at f
  have e : ∑ j, actual x s j = corr x s :=
    project_sum p111 (fun i => x i*x (i+s))
  rw [e] at f
  exact f

def balanced (a b : I → ℤ) (r : P → I) (s : I) : Prop :=
  3*(count a r s + count b r s) = total a r s + total b r s

theorem at_lag {a b : I → ℤ}
    (h : ∀ i, (a i=1 ∨ a i= -1) ∧ (b i=1 ∨ b i= -1))
    (p : Relaxation (project p111 a) (project p111 b))
    {r : P → I} (hr : ∀ j, p111 (r j)=j) {s : I} (hs : p111 s ≠ 0) :
    corr a s + corr b s = -2 ↔ balanced a b r s := by
  have e := p.2 (p111 s)
  rw [if_neg hs] at e
  have u := formula (fun i => (h i).1) hr s
  have v := formula (fun i => (h i).2) hr s
  unfold balanced
  constructor <;> intro w <;> linarith only [e,u,v,w]

theorem central {a b : I → ℤ}
    (h : ∀ i, (a i=1 ∨ a i= -1) ∧ (b i=1 ∨ b i= -1))
    (p : Relaxation (project p111 a) (project p111 b)) :
    corr a 111 + corr b 111 = -2 ∧ corr a 222 + corr b 222 = -2 := by
  have rev (x : I → ℤ) : corr x 222 = corr x 111 := by
    calc
      _ = ∑ i : I, x (111+i) * x (111+i+222) :=
        (Equiv.sum_comp (Equiv.addLeft 111) (fun i => x i*x (i+222))).symm
      _ = _ := by
        refine sum_congr rfl ?_
        intro i _
        rw [add_comm 111 i,add_assoc,show (111:I)+222=0 by decide,add_zero,mul_comm]
  have c : corr (project p111 a) (p111 0) + corr (project p111 b) (p111 0) =
      668 - 6 := by rw [map_zero, p.2, if_pos rfl]
  rw [project_corr,project_corr,fiber,fiber,zero_add,zero_add,
      sign_energy a (fun j => (h j).1),sign_energy b (fun j => (h j).2),
      rev a,rev b] at c
  rw [rev a,rev b]
  constructor <;> linarith only [c]

/-- A criterion on arbitrary sign words. It has no skewness or symmetry assumptions. -/
theorem criterion {a b : I → ℤ}
    (h : ∀ i, (a i=1 ∨ a i= -1) ∧ (b i=1 ∨ b i= -1))
    {r : P → I} (hr : ∀ j, p111 (r j)=j) :
    IsPair a b ↔ Relaxation (project p111 a) (project p111 b) ∧
      ∀ s : I, p111 s ≠ 0 → balanced a b r s := by
  constructor
  · intro hp
    have p := necessary111 hp
    refine ⟨p,fun s hs => (at_lag h p hr hs).mp (hp.2.2.2 s ?_)⟩
    exact fun e => hs (by rw [e,map_zero])
  · rintro ⟨p,e⟩
    have a1 := (p.1 (project p111 a) (by simp)).1
    have b1 := (p.1 (project p111 b) (by simp)).1
    rw [project_sum] at a1 b1
    refine ⟨h,a1,b1,?_⟩
    intro s hs
    by_cases k : p111 s = 0
    · have z : s ∈ (univ.filter fun i : I => p111 i=0) := mem_filter.mpr ⟨mem_univ _,k⟩
      rw [TripleMoments.at_zero] at z
      simp only [mem_insert,mem_singleton] at z
      rcases z with f|f|f
      · exact (hs f).elim
      · exact f.symm ▸ (central h p).1
      · exact f.symm ▸ (central h p).2
    · exact (at_lag h p hr k).mpr (e s k)

end Legendre.LiftCounts
