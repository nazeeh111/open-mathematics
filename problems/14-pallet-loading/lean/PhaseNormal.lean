import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

/-! Monochromatic substitutions have a normal form by insertions only.
A symbol may represent a residue class of a left edge. The alphabet is
arbitrary. No bound on the size of a substitution is assumed. -/
namespace PalletLoading.Phase
open List

variable {α : Type*} {b m u v k t : ℕ}

/-- A single price unit is charged for a change of residue. -/
def price (b u v : ℕ) : ℕ := if u % b = v % b then 0 else 1

theorem price_le (b u v : ℕ) : price b u v ≤ 1 := by
  unfold price
  split <;> omega

theorem combine_price {i j : ℕ} (h : i + m + v = j + u) :
    price b i j ≤ price b 0 m + price b u v := by
  by_cases a : 0 % b = m % b
  · by_cases c : u % b = v % b
    · have e : Nat.ModEq b (m+v) u := by
        have e₁ : Nat.ModEq b m 0 := a.symm
        have e₂ : Nat.ModEq b v u := c.symm
        simpa using e₁.add e₂
      have cmp : Nat.ModEq b (i + (m+v)) (j + u) := by rw [← Nat.add_assoc,h]
      have eq : i % b = j % b := e.add_right_cancel cmp
      simp [price,eq]
    rw [show price b u v = 1 by simp [price,c]]
    exact le_trans (price_le b i j) (by omega)
  rw [show price b 0 m = 1 by exact if_neg a]
  exact le_trans (price_le b i j) (by omega)

/-- The bound is a budget. Every actual insertion has positive length. -/
inductive Built (b : ℕ) : List α → ℕ → Prop
  | empty (k : ℕ) : Built b [] k
  | insert {l r : List α} {n c k : ℕ} (x : α) (pos : 0 < n)
      (old : Built b (l ++ r) c) (cost : c + price b 0 n ≤ k) :
      Built b (l ++ replicate n x ++ r) k

theorem Built.weaken {w : List α} (h : Built b w k) (le : k ≤ t) : Built b w t := by
  cases h with
  | empty => exact .empty _
  | insert x pos old cost => exact .insert x pos old (le_trans cost le)

theorem Built.put {l r : List α} (h : Built b (l ++ r) k) (x : α) (m : ℕ) :
    Built b (l ++ replicate m x ++ r) (k + price b 0 m) := by
  by_cases z : m = 0
  · subst m
    simpa using h.weaken (Nat.le_add_right k (price b 0 0))
  exact .insert x (by omega) h le_rfl

private theorem monochrome_left {p s : List α} {x : α}
    (h : replicate m x = p ++ s) : p = replicate p.length x := by
  apply eq_replicate_iff.mpr
  refine ⟨rfl,?_⟩
  intro y hy
  have e : y ∈ replicate m x := by rw [h]; exact mem_append.mpr (.inl hy)
  exact (mem_replicate.mp e).2

private theorem monochrome_right {p s : List α} {x : α}
    (h : replicate m x = p ++ s) : s = replicate s.length x := by
  apply eq_replicate_iff.mpr
  refine ⟨rfl,?_⟩
  intro y hy
  have e : y ∈ replicate m x := by rw [h]; exact mem_append.mpr (.inr hy)
  exact (mem_replicate.mp e).2

/-- If a nonempty run starts after a prefix p of the word on the left,
it either starts beyond the leading run, or both runs have the same
letter and the intervening prefix is entirely that letter. -/
private theorem align {a x : α} {p r s : List α} (hu : 0 < u)
    (h : replicate m a ++ r = p ++ (replicate u x ++ s)) :
    (∃ w, p = replicate m a ++ w ∧ r = w ++ (replicate u x ++ s)) ∨
    (a = x ∧ p = replicate p.length x) := by
  rcases append_eq_append_iff.mp h with z | ⟨w,hw,e⟩
  · exact .inl z
  cases w with
  | nil =>
    left
    refine ⟨[],?_,?_⟩
    · simp at hw
      simp [hw]
    · simpa using e.symm
  | cons y ys =>
    have ya : y = a := by
      have mem : y ∈ replicate m a := by rw [hw]; simp
      exact (mem_replicate.mp mem).2
    have yx : x = y := by
      cases u with
      | zero => omega
      | succ n => simp only [replicate_succ,cons_append,cons.injEq] at e; exact e.1
    have ax := ya.symm.trans yx.symm
    right
    exact ⟨ax,by rw [← ax]; exact monochrome_left hw⟩

/-- Once the starts agree up to monochromatic fragments, the two
remaining tails also agree after dropping monochromatic prefixes. -/
private theorem tails {x : α} {r s : List α}
    (h : replicate m x ++ r = replicate u x ++ s) :
    ∃ w i j, r = replicate i x ++ w ∧ s = replicate j x ++ w := by
  rcases append_eq_append_iff.mp h with ⟨z,hz,e⟩ | ⟨z,hz,e⟩
  · refine ⟨s,z.length,0,?_,by simp⟩
    exact e.trans (congrArg (fun z => z ++ s) (monochrome_right hz))
  · refine ⟨r,0,z.length,by simp,?_⟩
    exact e.trans (congrArg (fun z => z ++ r) (monochrome_right hz))

/-- Overlapping the last inserted run lets the two operations be
replaced by just one earlier substitution, of no greater price. -/
private theorem overlap {a x : α} {l r p s : List α}
    (e : l ++ replicate m a ++ r = p ++ replicate u x ++ s)
    (ax : a = x) (common : ∃ w i j, l = w ++ replicate i x ∧ p = w ++ replicate j x)
    (v : ℕ) :
    ∃ L R i j, l ++ r = L ++ replicate i x ++ R ∧
      p ++ replicate v x ++ s = L ++ replicate j x ++ R ∧
      price b i j ≤ price b 0 m + price b u v := by
  subst a
  obtain ⟨w,g,h,rfl,rfl⟩ := common
  have e' : replicate (g+m) x ++ r = replicate (h+u) x ++ s := by
    apply append_cancel_left (as:=w)
    simpa only [replicate_add,append_assoc] using e
  obtain ⟨z,c,d,rfl,rfl⟩ := tails e'
  refine ⟨w,z,g+c,h+v+d,?_,?_,?_⟩
  · simp only [replicate_add,append_assoc]
  · simp only [replicate_add,append_assoc]
  · have len := congrArg List.length e'
    simp only [length_append,length_replicate] at len
    apply combine_price
    omega

/-- Normalization. Commute a disjoint rewrite through the last insertion,
or combine them on their monochromatic union. This accepts arbitrary
prefixes and suffixes, so neither chosen block needs to be maximal. -/
theorem Built.rewrite {w : List α} (h : Built b w k)
    {p s : List α} {x : α} {u : ℕ} (v : ℕ)
    (e : w = p ++ replicate u x ++ s) :
    Built b (p ++ replicate v x ++ s) (k + price b u v) := by
  induction h generalizing p s u v x with
  | empty k =>
    have len := congrArg List.length e
    simp only [length_nil,length_append,length_replicate] at len
    have h : u = 0 := by omega
    subst u
    have old : Built b (p ++ s) k := by
      simp at e
      rw [e.1,e.2]
      exact .empty _
    exact old.put x v
  | @insert l r m c K a pos old cost ih =>
    by_cases hu : u = 0
    · subst u
      have prev : Built b (p ++ s) K := by
        simp only [replicate_zero,append_nil] at e
        rw [← e]
        exact .insert a pos old cost
      exact prev.put x v
    have merge (ax : a = x)
        (common : ∃ z i j, l = z ++ replicate i x ∧ p = z ++ replicate j x) :
        Built b (p ++ replicate v x ++ s) (K + price b u v) := by
      obtain ⟨L,R,i,j,src,dst,le⟩ := overlap (b:=b) e ax common v
      rw [dst]
      exact (ih j src).weaken (by omega)
    have h' : l ++ (replicate m a ++ r) = p ++ (replicate u x ++ s) := by
      simpa only [append_assoc] using e
    rcases append_eq_append_iff.mp h' with ⟨z,hp,he⟩ | ⟨z,hl,he⟩
    · rcases align (Nat.pos_of_ne_zero hu) he with ⟨mid,hm,hr⟩ | ⟨ax,hz⟩
      · have earlier : l ++ r = (l ++ mid) ++ replicate u x ++ s := by
          rw [hr]; simp only [append_assoc]
        have next := ih v earlier
        have last : Built b (l ++ replicate m a ++ (mid ++ replicate v x ++ s))
            (K + price b u v) := by
          apply Built.insert (c:=c + price b u v) a pos _ (by omega)
          simpa only [append_assoc] using next
        rw [hp,hm]
        simpa only [append_assoc] using last
      · apply merge ax
        exact ⟨l,0,z.length,by simp,hp.trans (congrArg (fun z => l ++ z) hz)⟩
    · rcases align pos he with ⟨mid,hm,hs⟩ | ⟨xa,hz⟩
      · have earlier : l ++ r = p ++ replicate u x ++ (mid ++ r) := by
          rw [hl,hm]; simp only [append_assoc]
        have next := ih v earlier
        have last : Built b ((p ++ replicate v x ++ mid) ++ replicate m a ++ r)
            (K + price b u v) := by
          apply Built.insert (c:=c + price b u v) a pos _ (by omega)
          simpa only [append_assoc] using next
        rw [hs]
        simpa only [append_assoc] using last
      · apply merge xa.symm
        refine ⟨p,z.length,0,?_,by simp⟩
        rw [xa] at *
        exact hl.trans (congrArg (fun z => p ++ z) hz)

/-- A sequence of substitutions with its exact price. Either count may
be zero. Appending a step uses the same arbitrary context on both sides. -/
inductive Edits (b : ℕ) : List α → List α → ℕ → Prop
  | start (w : List α) : Edits b w w 0
  | step {w l r : List α} {u v k : ℕ} {x : α}
      (prev : Edits b w (l ++ replicate u x ++ r) k) :
      Edits b w (l ++ replicate v x ++ r) (k + price b u v)

variable {w y z : List α}

theorem Edits.normal (path : Edits b w y k) (h : Built b w t) :
    Built b y (t + k) := by
  induction path with
  | start => exact h
  | @step l r u v c x _ ih =>
    rw [← Nat.add_assoc]
    exact ih.rewrite (p:=l) (s:=r) (u:=u) (x:=x) v rfl

theorem Edits.compose (h : Edits b w y k) (g : Edits b y z t) :
    Edits b w z (k+t) := by
  induction g with
  | start => exact h
  | step _ ih =>
    rw [← Nat.add_assoc]
    exact .step ih

theorem price_symm (b u v : ℕ) : price b u v = price b v u := by
  simp only [price,eq_comm (a:=u%b) (b:=v%b)]

theorem Edits.reverse (h : Edits b w y k) : Edits b y w k := by
  induction h with
  | start => exact .start _
  | @step l r u v k x _ ih =>
    have one : Edits b (l ++ replicate v x ++ r) (l ++ replicate u x ++ r)
        (0 + price b v u) := .step (.start _)
    rw [price_symm b u v,Nat.add_comm k,← Nat.zero_add (price b v u)]
    exact one.compose ih

/-- A monochrome starting word itself costs at most one. -/
theorem normalized {n : ℕ} {x : α} (path : Edits b (replicate n x) w k) :
    Built b w (price b 0 n + k) := by
  have h : Built b (([] : List α) ++ []) 0 := .empty _
  apply path.normal
  simpa using h.put x n

#print axioms combine_price
#print axioms Built.rewrite
#print axioms Edits.normal
#print axioms Edits.reverse
#print axioms normalized
end PalletLoading.Phase
