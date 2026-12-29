import Direct.ProbeSharp
import Direct.ProbeOrder
import Direct.ProbeBank
import Direct.ProbeExtract
import Direct.ProbeGuide
import Direct.ProbeThreshold
import Direct.ProbeTransfer

/-! Check the types consumed by the paper separately from the proofs.
The sharp upper bounds and the probe threshold need no sampling
hypotheses. The lower-bound components below list their premises. -/

open Finset UniformBarrier Direct.Probe
open scoped Classical
noncomputable section
namespace CheckProbes

section Bounds
variable {I : Type} {h q d s : ℕ}

def Fits (f : Input I → Bool) (depth leaves : ℕ) :=
  ∃ t : UniformBarrier.Tree I, height t ≤ depth ∧ t.leaves ≤ leaves ∧ t.run = f

def Yes (f : Graph h → Input I → Bool) (depth leaves : ℕ) :=
  ∀ G, (∃ w : Fin h → Fin h, ∀ i j, i < j → G ((i,w i),(j,w j)) = true) →
    Fits (f G) depth leaves

theorem signed [DecidableEq I] (z : I) (a : Input I → Bool)
    (S : Input I → Finset (Edge h))
    (fresh : ∀ x b, a (put z b x) = a x ∧ S (put z b x) = S x)
    (probes : ∀ x, (S x).card ≤ q)
    (yes : Yes (fun G x => (a x && decide (∀ e ∈ S x, G e = false)) != x z) d s)
    (room : q+1 ≤ h) (G : Graph h) :
    Fits (fun x => (a x && decide (∀ e ∈ S x, G e = false)) != x z)
      (1+(q+1)*(d-1)) (2*(s/2)^(q+1)) := by
  exact signed_target z a S fresh probes yes room G

theorem majority_vote (p : Input I → Reader h) (cost : ∀ x, (p x).cost ≤ q)
    (yes : Yes (fun G x => (p x).run G) d s) (room : 2*q+1 ≤ h) (G : Graph h) :
    Fits (fun x => (p x).run G) ((2*q+1)*d) (s^(2*q+1)) := by
  exact majority (adaptive_local p cost) yes room G

theorem under (p : Input I → Reader h) (cost : ∀ x, (p x).cost ≤ q) (small : q < h*h)
    (yes : Yes (fun G x => (p x).run G) d s)
    (S : Finset (Edge h)) (G : Graph h) (sub : ∀ e, G e = false → e ∈ S) :
    let m := (S.powerset.filter (fun T => T.card ≤ q)).card
    Fits (fun x => (p x).run G) (m*d) (s^m) := by
  exact Threshold.bound p cost small yes S G sub

theorem at_limit (rows : 2 ≤ h) (m : ℕ) :
    ∃ p : Input (Option (Fin m)) → Reader h, (∀ x, (p x).cost ≤ h*h) ∧
      Yes (fun G x => (p x).run G) 1 2 ∧
      ∀ t : UniformBarrier.Tree (Option (Fin m)),
        (∀ x, t.run x = (p x).run (fun _ => false)) → m+1 ≤ height t := by
  exact Threshold.boundary rows (le_refl _) m

end Bounds

open Direct.Ordered

theorem affine {I J : Type} [Fintype I] [Fintype J]
    (m : J → List I) (order : I → ℕ) :
    ∃ P : Finset I, P.card ≤ Fintype.card J ∧
      (∀ x y, questions m x = questions m y → (∀ i ∉ P, x i = y i) → x = y) ∧
      (∀ x y : Input I, ∃ z, questions m z = questions m x ∧ ∀ i ∉ P, z i = y i) ∧
      (∀ x y, questions m x = questions m y → ∀ b : ℕ,
        (∀ i ∉ P, b < order i → x i = y i) → ∀ i, b < order i → x i = y i) := by
  exact pivots m order

theorem joint {W S B : Type} [DecidableEq W] [DecidableEq B]
    (slots : W → Finset S) (bin : S → B) (d g : ℕ)
    (enough : ∀ L : Finset W, L.card ≤ g →
      L.card*d ≤ (L.biUnion fun w => (slots w).image bin).card)
    (L : Finset W) (size : L.card ≤ g) :
    ∃ pick : L × Fin d → S, (∀ i, pick i ∈ slots i.1.val) ∧ Function.Injective (bin ∘ pick) := by
  exact Direct.SlotsTest.reserve slots bin enough L size

open Direct.Bank

theorem shared {I A : Type} [Fintype A] [DecidableEq A] [DecidableEq I]
    (S : A × A → Finset I) (d : ℕ) (design : Design S d) (P : Finset I) :
    ∃ U : Finset (A ⊕ A), U.card ≤ P.card ∧
      ∀ (side : Bool) (x : Input I), (∀ i ∉ P, x i = side) →
        ∀ j, endpoint side j ∉ U → vote S d x j = side := by
  exact missed S design P

open Direct.Guide

theorem small_tree {I R A C H : Type} [Fintype C] [Fintype H] {b w d e : ℕ}
    (hit : Input I → A → R → Prop) (group : R → C) (price : C → ℕ)
    (block : R → H) (mark : R → Input I → Bool)
    (U : Finset R) (duels : Duels hit group price U)
    (owner : A → R) (ptr : R → Input I → Finset R)
    (one : ∀ r x, (ptr r x).card ≤ 1)
    (read : ∀ r, Reads (ptr r) d)
    (points : ∀ x a r, hit x a r → owner a ∈ ptr r x)
    (markers : ∀ r, Reads (mark r) e)
    (cover : ∀ x a, (∃ j, hit x a j) → ∃ j ∈ U, hit x a j)
    (pass : Input I → R → Prop)
    (process : Pipeline I R (Fintype.card H) 1 b pass)
    (test : R → Input I → Bool) (cost : ∀ r, Reads (test r) w)
    (confirm : confirms hit block mark owner pass test) :
    let depth := (∑ r ∈ U, price (group r)) + Fintype.card C*d + Fintype.card C*e + b + w
    ∃ t : UniformBarrier.Tree I, height t ≤ depth ∧ t.leaves ≤ 2^depth ∧
      t.run = answers hit block mark owner pass := by
  exact Direct.Guide.tree hit group price block mark U duels owner ptr one read points
    markers cover process test cost confirm

open Direct.Probe.Charge

theorem many
    {M C X I V W S Bn J Y B : Type} {h p l e u q f g a c K d : ℕ}
    [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype C] [Nonempty V] [DecidableEq Bn] [DecidableEq W] [Nonempty W]
    [NeZero h] [Fintype B] [DecidableEq B]
    (F : Fin h → Pencil X I p) (code : M → X → V) (column : Fin h → V → Fin h)
    (H : J → (X → V) → Y) (read : J → Finset X)
    (r : Finset B → Input B → Charge M C X V W S Bn J Y)
    (good : ∀ S x, S.card ≤ K → (r S x).Valid code c l K d f)
    (large : 4 ≤ p) (distance : ∀ i, distanceOnLines (F i) code)
    (small : Fintype.card C < 2^e)
    (locality : ∀ j Y Z, (∀ x ∈ read j, Y x = Z x) → H j Y = H j Z)
    (few : ∀ j, (read j).card ≤ a) (hu : 0 < u)
    (gap : Expansion H q u K)
    (room : u*e*(a*l) + q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))) ≤ f)
    (line : 0 < f) (budget : u*e ≤ g) :
    ∃ L : Finset B → Input B → Finset (Fin h → Fin h),
      (∀ S x, (L S x).card ≤ q) ∧
      ∀ (G : Graph h) (target typ : Input B → Bool) (Z : ℕ),
        Editable target typ (fun S x => decide ((r S x).Covers F code column H d f g q c G)) K Z →
        ∀ t : UniformBarrier.Tree B,
          16*(univ.filter fun x => typ x = false).card ≤ Fintype.card (Input B) →
          16*(univ.filter fun x => (t.run x != target x) = true).card*2^Z ≤
            Fintype.card (Input B) →
          16*t.leaves ≤ 2^(K+1) →
          13*Fintype.card (Input B) ≤ 16*(univ.filter fun x =>
            (t.tested x).card ≤ K ∧ ∃ w ∈ L (t.tested x) x,
              ∀ i j, i < j → G ((i,w i),(j,w j)) = true).card := by
  obtain ⟨L,short,carry⟩ := extract_many F code column H read r good large distance small locality few hu
    gap room line budget
  refine ⟨L,short,?_⟩
  intro G target typ Z edit t reliable accurate tiny
  refine (carry G target typ Z edit t reliable accurate tiny).trans (Nat.mul_le_mul_left 16 (card_le_card ?_))
  intro x hx
  obtain ⟨_,fewBits,solution⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,fewBits,solution⟩

#print axioms signed
#print axioms majority_vote
#print axioms under
#print axioms at_limit
#print axioms affine
#print axioms joint
#print axioms shared
#print axioms small_tree
#print axioms many

end CheckProbes
