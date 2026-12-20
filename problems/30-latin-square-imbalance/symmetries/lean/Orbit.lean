import Equality
import Mathlib.Data.Finset.Max

/-!
Deleting one symbol from an attaining table.  The row set is arbitrary.
The transitivity is a property of its remaining distances alone.
-/
namespace Balance.RowSymmetry
open Finset

variable {R : Type*} {x : R → ℤ} {d : R → R → ℤ}

def TransitiveOn (d : R → R → ℤ) : Prop :=
  ∀ i j, ∃ g : Equiv.Perm R, g i = j ∧ ∀ u v, d (g u) (g v) = d u v

def Fits (x : R → ℤ) (d : R → R → ℤ) : Prop :=
  ∀ i j, d i j = |x i - x j| ∨ d i j = |x i - x j| - 2

private lemma band (h : Fits x d) (u v : R) :
    |x u - x v| - 2 ≤ d u v ∧ d u v ≤ |x u - x v| := by
  have := h u v
  omega

private lemma ends (h : Fits x d) (ht : TransitiveOn d) (a b : R)
    (ha : ∀ i, x a ≤ x i) (hb : ∀ i, x i ≤ x b) (i : R) :
    x i ≤ x a + 2 ∨ x b - 2 ≤ x i := by
  obtain ⟨g,hg,hd⟩ := ht a i
  have e := hd a b
  rw [hg] at e
  have u := (band h a b).1
  have v := (band h i (g b)).2
  rw [abs_eq_max_neg] at u v
  have := ha (g b)
  have := hb (g b)
  omega

private lemma missing (inj : Function.Injective x) (h : Fits x d)
    (ht : TransitiveOn d) (a b : R) (ha : ∀ i, x a ≤ x i)
    (hb : ∀ i, x i ≤ x b) (wide : x a + 4 < x b)
    (c f : R) (hc : x c = x a + 2) (hf : x f = x b - 2) : False := by
  have high := (band h a b).1
  rw [abs_eq_max_neg] at high
  obtain ⟨g,hg,hd⟩ := ht b f
  have p := hd a b
  rw [hg] at p
  have upper := (band h (g a) f).2
  rw [abs_eq_max_neg] at upper
  have pg : g a = a := inj (by have := ha (g a); have := hb (g a); omega)
  rw [pg] at p
  have unique (z : R) (hz : d c z = d a b) : z = b := by
    have h' := (band h c z).2
    rw [abs_eq_max_neg] at h'
    have := ha z
    have := hb z
    exact inj (by omega)
  obtain ⟨u,hu,he⟩ := ht a c
  have pb := he a b
  have pf := he a f
  rw [hu] at pb pf
  have same : f = b := u.injective ((unique (u f) (pf.trans p)).trans (unique (u b) pb).symm)
  have xf : x f = x b := congrArg x same
  omega

private lemma parity (h : Fits x d) (g : Equiv.Perm R)
    (hg : ∀ u v, d (g u) (g v) = d u v)
    (i : R) (hi : x i % 2 ≠ x (g i) % 2) (j : R) :
    x j % 2 + x (g j) % 2 = 1 := by
  have a := h i j
  have b := h (g i) (g j)
  have := hg i j
  rw [abs_eq_max_neg] at a b
  omega

variable [Fintype R]

private lemma four (inj : Function.Injective x) (a b c e : ℤ)
    (hs : ∀ i, x i = a ∨ x i = b ∨ x i = c ∨ x i = e) :
    Fintype.card R ≤ 4 := by
  classical
  have sub : univ.image x ⊆ ({a,b,c,e} : Finset ℤ) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simpa using hs i
  have h := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at h
  have := card_insert_le a ({b,c,e} : Finset ℤ)
  have := card_insert_le b ({c,e} : Finset ℤ)
  have := card_insert_le c ({e} : Finset ℤ)
  have := card_singleton e
  omega

private lemma five (inj : Function.Injective x) (a b c e f : ℤ)
    (hs : ∀ i, x i = a ∨ x i = b ∨ x i = c ∨ x i = e ∨ x i = f) :
    Fintype.card R ≤ 5 := by
  classical
  have sub : univ.image x ⊆ ({a,b,c,e,f} : Finset ℤ) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simpa using hs i
  have h := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at h
  have := card_insert_le a ({b,c,e,f} : Finset ℤ)
  have := card_insert_le b ({c,e,f} : Finset ℤ)
  have := card_insert_le c ({e,f} : Finset ℤ)
  have := card_insert_le e ({f} : Finset ℤ)
  have := card_singleton f
  omega

theorem rank_bound (inj : Function.Injective x) (h : Fits x d)
    (ht : TransitiveOn d) : Fintype.card R ≤ 4 := by
  classical
  by_cases ne : (univ : Finset R).Nonempty
  · obtain ⟨a,_,hma⟩ := exists_min_image univ x ne
    obtain ⟨b,_,hmb⟩ := exists_max_image univ x ne
    have ha (i : R) := hma i (mem_univ i)
    have hb (i : R) := hmb i (mem_univ i)
    have he := ends h ht a b ha hb
    have bound : Fintype.card R ≤ 5 := by
      by_cases hn : x a + 4 < x b
      · by_cases hc : ∃ c, x c = x a + 2
        · obtain ⟨c,hc⟩ := hc
          apply five inj (x a) (x a+1) (x a+2) (x b-1) (x b)
          intro i
          have : x i ≠ x b - 2 := missing inj h ht a b ha hb hn c i hc
          have := he i
          have := ha i
          have := hb i
          omega
        · apply five inj (x a) (x a+1) (x b-2) (x b-1) (x b)
          intro i
          have hne : x i ≠ x a + 2 := fun e => hc ⟨i,e⟩
          have := he i
          have := ha i
          have := hb i
          omega
      · apply five inj (x a) (x a+1) (x a+2) (x a+3) (x a+4)
        intro i
        have := ha i
        have := hb i
        omega
    by_cases heven : ∀ i, x i % 2 = x a % 2
    · apply four inj (x a) (x a+2) (x b-2) (x b)
      intro i
      have := heven i
      have := heven b
      have := ha i
      have := hb i
      have := he i
      omega
    · obtain ⟨i,hi⟩ := not_forall.mp heven
      obtain ⟨g,hg,hd⟩ := ht a i
      have hp := parity h g hd a (by rw [hg]; exact Ne.symm hi)
      have sum : (∑ j, (x j % 2 + x (g j) % 2)) = (Fintype.card R : ℤ) := by
        simp_rw [hp]
        simp
      rw [sum_add_distrib, Equiv.sum_comp g (fun j => x j % 2)] at sum
      omega
  · have z := not_nonempty_iff_eq_empty.mp ne
    simpa using (show (univ : Finset R).card ≤ 4 by rw [z]; simp)

variable {N : ℕ}

/-- Ordinary sum with a single symbol omitted, indexed by an injection of rows. -/
def deleted (P : Layout N) (s : Fin N) (r : R → Fin N) (i j : R) : ℤ :=
  ∑ t ∈ univ.erase s, |((P.pos (r i) t).val : ℤ) - (P.pos (r j) t).val|

theorem after_one (P : Layout N) (hn : N % 3 = 1)
    (hit : P.imbalance = 4*(N : ℚ)*(N-1)/9)
    (s : Fin N) (r : R ↪ Fin N) (ht : TransitiveOn (deleted P s r)) :
    Fintype.card R ≤ 4 := by
  classical
  let x (i : R) : ℤ := (P.pos (r i) s).val
  let d (i j : R) := if i = j then (0 : ℤ) else low N - deleted P s r i j
  have inj : Function.Injective x := by
    intro i j h
    apply r.injective
    apply (P.col s).injective
    apply Fin.ext
    exact_mod_cast (show ((P.pos (r i) s).val : ℤ) = (P.pos (r j) s).val from h)
  apply rank_bound (d := d) inj
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · have hsum : deleted P s r i j + |x i - x j| = P.D (r i) (r j) := by
        exact sum_erase_add _ _ (mem_univ s)
      have hw := (P.equality hn).mp hit (r i) (r j) (r.injective.ne hij)
      dsimp [d]
      rw [if_neg hij]
      omega
  · intro i j
    obtain ⟨g,e,hg⟩ := ht i j
    exact ⟨g,e,fun u v => by simp only [d, hg, g.injective.eq_iff]⟩

#print axioms rank_bound
#print axioms after_one
end Balance.RowSymmetry
