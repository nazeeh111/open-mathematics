import Direct.PilotBound
import Direct.PilotSum
import Direct.PilotPins
import Direct.PilotBudget
import Direct.PilotTriple
import Direct.PilotGap
import Direct.PilotProgress
import Direct.PilotStep
import Direct.PilotEnable

/-! Independent consumers of discovery, simulation and composition bounds. -/

open Finset Direct.Pilot
open scoped Classical
noncomputable section
namespace CheckPilot

section
variable {I : Type} [DecidableEq I] {f : (I → Bool) → Bool}
  {C S U : Finset I} {A B : I → Finset I} {k : ℕ}

theorem branch (ok : permits f C k) (count : S.card = k+1)
    (p : ∀ i ∈ S, Obs f true (A i)) (n : ∀ i ∈ S, Obs f false (B i))
    (e : ∀ i ∈ S, A i ∩ B i = {i}) (z : I → Bool)
    (a : ∀ i ∈ S, ∀ j ∈ A i, j ∈ U → z j = true)
    (b : ∀ i ∈ S, ∀ j ∈ B i, j ∈ U → z j = false)
    (small : ∀ i ∈ S, (A i \ U).card ≤ k) :
    (conflicts S A B).card ≤ (k+1)*k ∧
      ∃ i ∈ conflicts S A B, i ∈ C \ U :=
  bounded_branch ok count p n e z a b small

theorem missing {P : Finset I} {i : I} {L N : Finset (Finset I)}
    (minimal : ∀ q ∈ L, q ⊆ P → P ⊆ q) (m : i ∈ P)
    (hits : ∀ q ∈ N, ¬ Disjoint P q) (miss : ∀ q ∈ N, P ∩ q ≠ {i}) :
    hole L N (P.erase i) :=
  deletion minimal m hits miss

theorem pins {x : I → Bool} {j : I} (ok : permits f C 2)
    (free : Disjoint S C) (out : j ∉ C) (side : j ∉ S)
    (active : f (Function.update x j false) ≠ f (Function.update x j true))
    (p : ∀ i ∈ S, pinned f j i (x i)) : S.card ≤ 1 :=
  only_one ok free out side active p

omit [DecidableEq I] in
theorem failing (g : Bool → (I → Bool) → Bool) (y : I)
    (m : ∀ b, Monotone (g b)) (b : Bool)
    (hit : ∀ j z, z y = b → g j z = j)
    (miss : ∀ z, z y ≠ b → g false z = g true z)
    (z : I → Bool) (j : Bool) :
    g j z = if z y = b then j else !b :=
  on_pin g y m b hit miss z j
end

section
variable {X : Type} [DecidableEq X]
    {t : Test X} {C K x y z w : X → Bool} {i j : X}

omit [DecidableEq X] in
theorem moves (left : ∀ j, K j = true → x j = y j)
    (right : ∀ j, K j = true → x j = z j) (diff : t.run y ≠ t.run z) :
    ∃ q, t.query K x = some q ∧ K q = false :=
  Test.progress left right diff

theorem adjacent (d : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (a : ∀ k, K k = true → k ≠ i → x k = z k)
    (b : ∀ k, K k = true → k ≠ j → y k = z k)
    (p : t.pivot z i) (q : t.pivot z j) :
    t.earns C K x {i,j} ∨ t.earns C K y {i,j} :=
  Test.corners d a b p q

theorem crossed (a : ∀ k, K k = true → k ≠ i → x k = z k)
    (b : ∀ k, K k = true → x k = w k)
    (p : t.pivot z i) (q : t.pivot z j) (r : t.pivot w j) :
    t.earns C K x {i,j} :=
  Test.mixed a b p q r

theorem quarters [Fintype X] (g : (X → Bool) → Bool) (h : Bool → Bool → Bool)
    (d : i ≠ j) (shape : ∀ a, g a = h (a i) (a j)) :
    4*Profiles.count g = Fintype.card (X → Bool)*Profiles.mass h :=
  Profiles.quarter d shape

theorem narrowing [Fintype X] {l u f g : (X → Bool) → Bool} {a b c d : ℕ}
    (lo : ∀ x, l x ≤ f x) (hi : ∀ x, g x ≤ u x)
    (ok : ∀ x, f x ≤ g x) (change : l ≠ f ∨ u ≠ g)
    (s : Profiles.level l a) (n : Profiles.level f b)
    (v : Profiles.level g c) (p : Profiles.level u d) :
    c-b < d-a :=
  Profiles.shrink lo hi ok change s n v p
end

section
variable {X I : Type} [DecidableEq I] {x : I → X → Bool}
    {C K U : X → Bool} {A : Finset I} {i l : I} {t : Test X} {r : X} {f : I → ℕ}
    {V W b d : ℕ} {S : Finset X} {price : X → ℕ}

theorem balance (cur : ∀ j ∈ A, f j ≤ t.paid C K (x j))
    (ok : balanced A f) (first : ∀ j ∈ A, f i ≤ f j)
    (more : ∀ j, K j = true → U j = true)
    (ask : t.query K (x i) = some r) (got : U r = true) :
    let g := tick f i (t.miss C K (x i))
    balanced A g ∧ ∀ j ∈ A, g j ≤ t.paid C U (x j) :=
  Test.session cur ok first more ask got

theorem cost [DecidableEq X] (e : t.earns C K (x l) S) (u : l ∈ A)
    (ok : t.safe C price V) (pos : ∀ j, 1 ≤ price j)
    (prodCost : W = ∏ j ∈ S, price j) (limit : 2*V < 2^(d+1)*W)
    (loss : ∀ j ∈ A, f j ≤ t.paid C K (x j)) (bnd : balanced A f)
    (a : i ∈ A) (cheap : ∀ j ∈ A, f i ≤ f j) (one : b ≤ 1) :
    (∑ j ∈ A, f j) + b ≤ A.card*(d+1) :=
  Test.phase e u ok pos prodCost limit loss bnd a cheap one

omit [DecidableEq I] in
theorem total {w : I → ℕ} (inj : Set.InjOn w (A : Set I))
    (s : ∀ i ∈ A, 1 ≤ w i ∧ w i ≤ 4)
    (caps : ∀ i ∈ A, f i ≤ copies (w i)*(d+1)) (nz : 1 ≤ d) (data : b ≤ 2) :
    (∑ i ∈ A, f i) + b ≤ 18*d :=
  eighteen inj s caps nz data
end

section
variable {I : Type} {V H P d t extra : ℕ} {S : Finset I} {K v B : I → ℕ}

theorem nested (parent : V^9 ≤ H)
    (products : P = ∏ i ∈ S, v i)
    (fees : ∀ i ∈ S, 2^(K i+108) ≤ B i^18)
    (volume : ∀ i ∈ S, B i ≤ 4*v i^9)
    (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ S.card)
    (bet : 2^d*P ≤ 2*V)
    (loss : t ≤ 18*d) (first : extra ≤ 18) :
    2^((∑ i ∈ S, K i)+t+extra+108) ≤ H^18 :=
  usual parent products fees volume limit choice bet loss first

theorem big {k b : ℕ} (h : 2^(k+108) ≤ b^18)
    (volume : 2*b ≤ H) (bet : 2^d*P ≤ 2*V)
    (large : V < 2*P) (cost : t ≤ 18*d) :
    2^(k+t+108) ≤ H^18 :=
  unique_case h volume bet large cost

theorem cap {k r : ℕ} (fee : 2^(k+108) ≤ H^18)
    (upper : H ≤ 4*V^9) (below : V ≤ 2^r) : k ≤ 162*r :=
  root_fee fee upper below
end
end CheckPilot

#print axioms CheckPilot.branch
#print axioms CheckPilot.pins
#print axioms CheckPilot.adjacent
#print axioms CheckPilot.crossed
#print axioms CheckPilot.balance
#print axioms CheckPilot.cost
#print axioms CheckPilot.total
#print axioms CheckPilot.nested
#print axioms CheckPilot.cap
