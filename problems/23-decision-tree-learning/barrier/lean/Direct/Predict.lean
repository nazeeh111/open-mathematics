import Direct.RankChecks

/-! Message and code coordinates each have separate small witnesses.
A shared set of additional positions suffices to pass from predicting
the code to re-encoding the predicted message. -/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {m N J t l d : ℕ} {E : Hom m N} {I : Type} [DecidableEq I]

def centers (E : Hom m N) (c : Fin J → Fin N) (x : Word m) : Word J :=
  fun j => E x (c j)

def Paths (E : Hom m N) (allow : I → Word m → Prop) (c : Fin J → Fin N)
    (p : Fin N → Fin J) (Z : Finset (Fin N)) (t : ℕ) :=
  ∀ i ∉ Z, ∃ S : Finset I, S.card ≤ t ∧
    ∀ x, Pass allow S x → E x i = E x (c (p i))

def predict (R : Fin d → Finset (Fin N)) (p : Fin N → Fin J) : Hom J d where
  toFun y := fun j => ∑ i ∈ R j, y (p i)
  map_add' x y := by
    funext j
    simp [sum_add_distrib]
  map_smul' a x := by
    funext j
    simp [mul_sum]

def Tells (allow : I → Word m → Prop) (v w : Word m → Bit) (t : ℕ) :=
  ∃ S : Finset I, S.card ≤ t ∧ ∀ x, Pass allow S x → v x = w x

omit [DecidableEq I] in
theorem read_on_paths {Z : Finset (Fin N)} {allow : I → Word m → Prop}
    {c : Fin J → Fin N} {p : Fin N → Fin J}
    (paths : Paths E allow c p Z t) (R : Finset (Fin N))
    (small : R.card ≤ l) (live : ∀ i ∈ R, i ∉ Z) (v : Word m → Bit)
    (read : ∀ x, v x = ∑ i ∈ R, E x i) :
    Tells allow v (fun x => ∑ i ∈ R, centers E c x (p i)) (l*t) := by
  classical
  choose! edges size equal using paths
  have bound : (R.biUnion edges).card ≤ l*t :=
    (card_biUnion_le_card_mul R edges t (fun i hi => size i (live i hi))).trans
      (Nat.mul_le_mul_right _ small)
  refine ⟨R.biUnion edges,bound,?_⟩
  intro x hx
  rw [read]
  exact sum_congr rfl (fun i hi =>
    equal i (live i hi) x (hx.mono (subset_biUnion_of_mem edges hi)))

/-- Keep the identity at live positions, including an unused center
coordinate if one occurs as a surviving input of another repair. -/
theorem repair_all (code : Shape E l) (pos : 0 < l)
    (Z : Finset (Fin N)) (few : 128*Z.card ≤ N) :
    ∀ j : Fin N, ∃ R : Finset (Fin N), R.card ≤ l ∧ (∀ i ∈ R, i ∉ Z) ∧
      (∀ x, E x j = ∑ i ∈ R, E x i) ∧ (j ∉ Z → R = {j}) := by
  intro j
  by_cases lost : j ∈ Z
  · obtain ⟨R,size,live,read⟩ := code.coordinate Z few j
    exact ⟨R,size,live,read,fun h => False.elim (h lost)⟩
  exact ⟨{j},by simpa using pos,by simpa using lost,by simp,fun _ => rfl⟩

theorem gather {Y : Type} (R : Finset Y) {width : ℕ} (bound : R.card ≤ width)
    {allow : I → Word m → Prop} {v w : Y → Word m → Bit}
    (each : ∀ y ∈ R, Tells allow (v y) (w y) t) :
    ∃ S : Finset I, S.card ≤ width*t ∧
      ∀ x, Pass allow S x → ∀ y ∈ R, v y x = w y x := by
  unfold Tells at each
  choose! edges size equal using each
  exact ⟨R.biUnion edges,(card_biUnion_le_card_mul R edges t size).trans
    (Nat.mul_le_mul_right _ bound),
    fun x hx y hy => equal y hy x (hx.mono (subset_biUnion_of_mem edges hy))⟩

def Consistent (allow : I → Word m → Prop) (E : Hom m N) (C : Word m → Word J)
    (L : Hom J m) (P : Hom J N) (l t : ℕ) :=
  (∀ i : Fin m, Tells allow (fun x => x i) (fun x => L (C x) i) (l*t)) ∧
  (∀ i : Fin N, Tells allow (fun x => E x i) (fun x => P (C x) i) (l*t)) ∧
  ∃ S : Finset I, S.card ≤ J*l*(l*t) ∧
    ∀ x, Pass allow S x → E (L (C x)) = P (C x)

theorem predict_all (code : Shape E l) (pos : 0 < l)
    {Z : Finset (Fin N)} (few : 128*Z.card ≤ N) {allow : I → Word m → Prop}
    {c : Fin J → Fin N} {p : Fin N → Fin J} (paths : Paths E allow c p Z t) :
    ∃ (L : Hom J m) (P : Hom J N), Consistent allow E (centers E c) L P l t := by
  choose R small live read using code.message Z few
  choose Q cap keeps agrees same using repair_all code pos Z few
  let L := predict R p
  let P := predict Q p
  let C := centers E c
  have message : ∀ i : Fin m, Tells allow (fun x => x i) (fun x => L (C x) i) (l*t) :=
    fun i => read_on_paths paths _ (small i) (live i) _ (read i)
  have encoded : ∀ i : Fin N, Tells allow (fun x => E x i) (fun x => P (C x) i) (l*t) :=
    fun i => read_on_paths paths _ (cap i) (keeps i) _ (agrees i)
  obtain ⟨U,budget,force⟩ := checks code P
  obtain ⟨S,size,matchU⟩ := gather (v := fun i x => E x i) (w := fun i x => P (C x) i)
    U budget (fun i _ => encoded i)
  refine ⟨L,P,message,encoded,S,size,?_⟩
  intro x hx
  obtain ⟨y,eq⟩ := force (C x) ⟨x,matchU x hx⟩
  have info : L (C x) = y := by
    funext j
    have origin : y j = ∑ i ∈ R j, E y i := read j y
    rw [origin,eq]
    change (∑ i ∈ R j, C x (p i)) = _
    refine sum_congr rfl fun i hi => ?_
    change C x (p i) = ∑ t ∈ Q i, C x (p t)
    rw [same i (live j i hi),sum_singleton]
  change E (L (C x)) = _
  rw [info]
  exact eq

end Direct.Parity
