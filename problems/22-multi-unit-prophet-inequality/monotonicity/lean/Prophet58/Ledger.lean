import Mathlib.Data.Nat.Basic

/-!
A kernel checker of the parameter cover and the scalar comparisons in
Appendix B. Its inputs include the cost and potential *bounds* emitted
by a run. The checker verifies their arithmetic consequences and the
corners. It does not check the recursion producing the two bounds.
-/

namespace Prophet58.Ledger

structure Row where
  id : ℕ
  l : ℕ
  u : ℕ
  lower : ℕ
  root : ℕ
  bill : ℕ

structure Slab where
  lo : ℕ
  hi : ℕ
  rows : List Row

def S : ℕ := 70368744177664

def tau (k : ℕ) : ℕ := if k = 1 then 820 else if k = 2 then 85 else 0

/-- At the lower left corner the polynomial times D has the form
(A D + B)/denom. All three coefficients here are integers. -/
def denom (k m : ℕ) := 100000*k*m*(k+m)
def A (k m : ℕ) :=
  (15250-tau k)*k*m*(k+m) - (1500*m*m+10000*k*m+10300*k*k)
def B (k m : ℕ) := 11750*m*k*m

def corner (x : Row) (m : ℕ) : Bool :=
  if x.l = 0 then
    decide ((x.lower*10000*m)^2*65 ≤ (S*(1525*m-1030))^2*(64*m))
  else
    decide (0 < A x.l m) &&
    decide ((x.lower*denom x.l m-S*B x.l m)^2*(x.l+m) ≤
           (S*A x.l m)^2*x.l*m)

/-- The sentinel l=u=0 covers the whole infinite ray k ≥ 64 M. -/
def checkRow (m t : ℕ) (x : Row) : Bool :=
  decide (x.l ≤ x.u) && decide (x.root + x.bill < x.lower) &&
  corner x m &&
  if x.l = 0 then
    decide (x.u = 0) && decide (x.bill = 0) && decide (t ≤ 3000) &&
    decide (S*S*t ≤ (x.lower-x.root-x.bill)^2*1000000)
  else
    (decide (6 ≤ m) || (decide (m = t) && decide (x.l = x.u) && decide (x.l < 64*m))) &&
    decide (S*S*x.u*t ≤ (x.lower-x.root-x.bill)^2*1000000*(x.u+t))

def line (m t last : ℕ) : ℕ → List Row → Bool
  | start,[] => decide (last < start)
  | start,x::xs =>
    decide (x.l ≤ start) && checkRow m t x && line m t last (x.u+1) xs

def stripe (left : ℕ) (right : ℕ → ℕ) (last : ℕ) : ℕ → List Slab → Bool
  | start,[] => decide (last < start)
  | start,s::ss =>
    decide (s.lo ≤ start) && decide (2 ≤ s.lo) && decide (s.lo ≤ s.hi) &&
    decide (s.hi ≤ last) && line s.lo s.hi (right s.hi) left s.rows &&
    stripe left right last (s.hi+1) ss

theorem line_sound {m t a k b : ℕ} {xs : List Row}
    (h : line m t b a xs = true) (ha : a ≤ k) (hb : k ≤ b) :
    ∃ x ∈ xs, x.l ≤ k ∧ k ≤ x.u ∧ checkRow m t x = true := by
  induction xs generalizing a with
  | nil =>
    simp only [line,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    simp only [line,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hu : k ≤ x.u
    · exact ⟨x,List.mem_cons_self,(Nat.le_trans h.1.1 ha),hu,h.1.2⟩
    · obtain ⟨y,hy,q⟩ := ih h.2 (show x.u+1 ≤ k by omega)
      exact ⟨y,List.mem_cons_of_mem _ hy,q⟩

def Hit (items : List Slab) (k M : ℕ) : Prop :=
  ∃ s ∈ items, 2 ≤ s.lo ∧ s.lo ≤ M ∧ M ≤ s.hi ∧ s.hi ≤ 6000 ∧
    ∃ row ∈ s.rows, row.l ≤ k ∧ k ≤ row.u ∧ checkRow s.lo s.hi row = true

theorem stripe_sound {left last start k M : ℕ} {right : ℕ → ℕ} {items : List Slab}
    (h : stripe left right last start items = true)
    (hi : last ≤ 6000) (hl : left ≤ k) (hr : ∀ t, M ≤ t → k ≤ right t)
    (ha : start ≤ M) (hb : M ≤ last) : Hit items k M := by
  induction items generalizing start with
  | nil =>
    simp only [stripe,decide_eq_true_eq] at h
    omega
  | cons s ss ih =>
    simp only [stripe,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,_⟩,h₂⟩,h₃⟩,h₄⟩ := h
    by_cases ht : M ≤ s.hi
    · exact ⟨s,List.mem_cons_self,h₁,Nat.le_trans h₀ ha,ht,Nat.le_trans h₂ hi,
        line_sound h₃ hl (hr s.hi ht)⟩
    obtain ⟨u,hu,hq⟩ := ih h₄ (show s.hi+1 ≤ M by omega)
    exact ⟨u,List.mem_cons_of_mem _ hu,hq⟩

end Prophet58.Ledger
