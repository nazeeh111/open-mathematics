import Direct.PrimeWeights

/-! Directed paths compare the weight needed by a zero pin with
the weights delivered by possible compensating one pins. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Primes.Price

set_option maxHeartbeats 1400000

variable {I : Type} {r : I → ℕ} {s : I → I → ℕ} {i j k : I} {n : ℕ} {c : ℝ}

structure Laws (r : I → ℕ) (s : I → I → ℕ) : Prop where
  split : ∀ i j k, i ≠ k → min (s i j) (s j k) ≤ s i k + 1
  rise : ∀ i j, r i+2 ≤ r j → s i j ≤ r i+1

inductive Path (r : I → ℕ) (s : I → I → ℕ) : ℕ → I → I → ℝ → Prop
  | nil (i : I) : Path r s 0 i i 0
  | snoc {n : ℕ} {i j k : I} {c : ℝ} (w : Path r s n i j c) (h : r k ≤ r j+1) :
      Path r s (n+1) i k (c+p (s j k+1))

theorem Path.nonneg (w : Path r s n i j c) : 0 ≤ c := by
  induction w with
  | nil => exact le_rfl
  | snoc _ _ ih => exact add_nonneg ih (pos _).le

theorem middle (w : Path r s n i j c) {v : ℝ} (positive : 0 < v) (atMost : v ≤ c) :
    ∃ n₁ n₂ a b x y, n₁ < n ∧ n₂ < n ∧ Path r s n₁ i a x ∧ Path r s n₂ b j y ∧
      c = x+p (s a b+1)+y ∧ x < v ∧ y ≤ c-v := by
  induction w with
  | nil => exact False.elim ((not_le.mpr positive) atMost)
  | @snoc n i j k c w h ih =>
    by_cases high : v ≤ c
    · obtain ⟨n₁,n₂,a,b,x,y,l,r₂,A,B,e,d,f⟩ := ih high
      exact ⟨n₁,n₂+1,a,b,x,y+p (s j k+1),by omega,by omega,A,B.snoc h,
        by linarith only [e],d,by linarith only [f]⟩
    exact ⟨n,0,j,k,c,0,by omega,by omega,w,.nil _,by simp,lt_of_not_ge high,
      sub_nonneg.mpr atMost⟩

def Reaches (s : I → I → ℕ) (i j : I) (t : ℕ) := i = j ∨ t ≤ s i j

theorem Laws.glue (good : Laws r s) {t : ℕ}
    (a : Reaches s i j (t+1)) (b : Reaches s j k (t+1)) :
    Reaches s i k t := by
  rcases a with rfl|a
  · rcases b with rfl|b
    · exact Or.inl rfl
    exact Or.inr (by omega)
  rcases b with rfl|b
  · exact Or.inr (by omega)
  by_cases e : i = k
  · exact Or.inl e
  have bd := good.split i j k e
  exact Or.inr (by omega)

/-- Bisect the path by cost. -/
theorem cheap (good : Laws r s) (w : Path r s n i j c) (t : ℕ)
    (small : c < p (t+2)) : Reaches s i j t := by
  induction n using Nat.strong_induction_on generalizing i j c t with
  | h n ih =>
    by_cases e : n = 0
    · subst n
      cases w
      exact Or.inl rfl
    have positive : 0 < c := by
      cases w with
      | nil => contradiction
      | snoc q _ => exact add_pos_of_nonneg_of_pos q.nonneg (pos _)
    obtain ⟨n₁,n₂,a,b,x,y,l,rr,A,B,eq,dx,dy⟩ := middle w
      (show 0 < c/2 by linarith) (by linarith)
    have edge : s a b+1 > t+2 := by
      by_contra! bad
      have u := falling bad
      linarith only [u,A.nonneg,B.nonneg,eq,small]
    have pay := shift (i := t+2) (j := t+2+2) (by omega)
    have first := ih n₁ l A (t+2) (by linarith only [small,pay,dx])
    have second := ih n₂ rr B (t+2) (by linarith only [small,pay,dy])
    have left : Reaches s i b (t+1) := good.glue first (Or.inr (by omega))
    exact good.glue left (show Reaches s b j (t+1) from
      second.imp_right (fun u => by omega))

theorem costs (good : Laws r s) (w : Path r s n i j c) (increase : r i+2 ≤ r j) :
    p (r i+4) ≤ c := by
  by_contra! small
  have near := cheap good w (r i+2) small
  have far := good.rise _ _ increase
  rcases near with eq|h
  · subst j; omega
  omega

theorem through (w : Path r s n i j c) (v : ℕ) (lo : r i ≤ v) (hi : v ≤ r j) :
    ∃ k n₁ n₂ x y, r k = v ∧ Path r s n₁ i k x ∧ Path r s n₂ k j y ∧ c = x+y := by
  induction w with
  | nil i => exact ⟨i,0,0,0,0,by omega,.nil _,.nil _,by simp⟩
  | @snoc n i j k c w h ih =>
    by_cases prev : v ≤ r j
    · obtain ⟨a,n₁,n₂,x,y,m,A,B,e⟩ := ih lo prev
      exact ⟨a,n₁,n₂+1,x,y+p (s j k+1),m,A,B.snoc h,by linarith only [e]⟩
    exact ⟨k,n+1,0,_,0,by omega,w.snoc h,.nil _,by simp⟩

theorem allowance (good : Laws r s) (w : Path r s n i j c) :
    p (r i)-c ≤ p (r j-1) := by
  by_cases high : r i+2 ≤ r j
  · have y := costs good w high
    by_cases rise : r i+4 ≤ r j
    · obtain ⟨k,n₁,n₂,x,z,e,A,B,cost⟩ := through w (r i+2) (by omega) high
      have f := costs good A e.ge
      have g := costs good B (by omega)
      rw [show r k+4 = r i+6 by omega] at g
      by_cases tall : r i+6 ≤ r j
      · obtain ⟨u,_,_,a,b,u_rank,C,D,sz⟩ := through B (r i+4) (by omega) rise
        have one := costs good C (by omega)
        have two := costs good D (by omega)
        rw [show r k+4 = r i+6 by omega] at one
        rw [show r u+4 = r i+8 by omega] at two
        linarith only [f,one,two,sz,cost,long (r i),pos (r j-1)]
      have ok := falling (show r j-1 ≤ r i+8 by omega)
      linarith only [f,g,cost,long (r i),ok]
    have u := falling (show r j-1 ≤ r i+2 by omega)
    have v := falling (show r i+4 ≤ r i+5 by omega)
    linarith only [u,v,y,short (r i)]
  have h := falling (show r j-1 ≤ r i by omega)
  linarith only [h,w.nonneg]

def values (r : I → ℕ) (s : I → I → ℕ) (j : I) : Set ℝ :=
  {u | ∃ n i c, Path r s n i j c ∧ u = p (r i)-c}

theorem payback (u : ℕ) : p (u-2) ≤ p u + p (u+3) := by
  by_cases h : 2 ≤ u
  · have e := short (u-2)
    rw [show u-2+2=u by omega,show u-2+5=u+3 by omega] at e
    exact e
  rw [half (show u-2 ≤ 2 by omega),half (show u ≤ 2 by omega)]
  exact le_add_of_nonneg_right (pos _).le

theorem over (good : Laws r s) (w : Path r s n i j c)
    (larger : p (r j) < p (r i)-c) :
    ∃ k, r k+1 = r j ∧ r j < s k j := by
  have h : r i < r j := by
    by_contra! no
    linarith only [larger,w.nonneg,falling no]
  obtain ⟨k,_,_,a,b,e,F,G,eq⟩ := through w (r j-1) (by omega) (by omega)
  have u := allowance good F
  rw [show r k-1=r j-2 by omega] at u
  have small : b < p (r j+1+2) := by
    linarith only [larger,u,eq,payback (r j)]
  have t := cheap good G (r j+1) small
  refine ⟨k,by omega,?_⟩
  rcases t with e' | t
  · subst k; omega
  exact t

structure Fair (r : I → ℕ) (s : I → I → ℕ) (d : ℕ) (b : I → ℝ) : Prop where
  lower : ∀ i, p (r i) ≤ b i
  upper : ∀ i, b i ≤ p (r i-1)
  full : ∀ i, r i = d → b i = p d
  edge : ∀ i j, r j ≤ r i+1 → b i - b j ≤ p (s i j+1)
  predecessor : ∀ i, p (r i) < b i → ∃ k, r k+1 = r i ∧ r i < s k i

theorem prices (good : Laws r s) (d : ℕ) (rank : ∀ i, r i ≤ d)
    (bound : ∀ i j, s i j ≤ d) :
    ∃ b : I → ℝ, Fair r s d b := by
  have mem : ∀ i, p (r i) ∈ values r s i := fun i => ⟨0,i,0,.nil i,by simp⟩
  have above : ∀ j, ∀ u ∈ values r s j, u ≤ p (r j-1) := by
    rintro j u ⟨_,_,_,w,rfl⟩
    exact allowance good w
  have cap : ∀ j, BddAbove (values r s j) := fun j => ⟨_,above j⟩
  let b := fun j => if r j = d then p d else sSup (values r s j)
  have lo : ∀ i, p (r i) ≤ b i := by
    intro i
    unfold b
    split
    · rename_i e; rw [e]
    exact le_csSup (cap i) (mem i)
  have hi : ∀ i, b i ≤ p (r i-1) := by
    intro i
    unfold b
    split
    · exact falling (by omega)
    exact csSup_le ⟨_,mem i⟩ (above i)
  refine ⟨b,lo,hi,fun i h => if_pos h,?_,?_⟩
  · intro i j near
    by_cases jlast : r j = d
    · have a := falling (show d-2 ≤ r i-1 by omega)
      have t := falling (show s i j+1 ≤ d+3 by have := bound i j; omega)
      have e : b j = p d := if_pos jlast
      linarith only [payback d,hi i,a,t,e]
    by_cases ilast : r i = d
    · have e : b i = p d := if_pos ilast
      linarith only [e,lo j,falling (rank j),pos (s i j+1)]
    apply sub_le_iff_le_add.mpr
    rw [show b i = sSup (values r s i) from if_neg ilast]
    apply csSup_le ⟨_,mem i⟩
    rintro x ⟨n,h,c,w,rfl⟩
    have e : p (r h) - (c + p (s i j + 1)) ∈ values r s j :=
      ⟨_,_,_,w.snoc near,rfl⟩
    have bd : p (r h) - (c + p (s i j + 1)) ≤ b j := by
      rw [show b j = sSup (values r s j) from if_neg jlast]
      exact le_csSup (cap j) e
    linarith only [bd]
  intro i high
  by_contra no
  apply (not_le.mpr high)
  unfold b
  split
  · rename_i e; rw [e]
  apply csSup_le ⟨_,mem i⟩
  rintro x ⟨n,u,c,w,rfl⟩
  exact le_of_not_gt (fun h => no (over good w h))

end Direct.Primes.Price
