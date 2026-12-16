import Direct.Stencil

/-!
Balance a rare event using one branch bit, a guard, and an exactly sized
compensation set in the guard. This is needed because the branch bit
can be a determined coordinate in a nonlinear graph.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Windows
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {u v w : ℕ} {P R : Input X → Prop} {Q : Input Y → Prop}

def Certificate.either (c : Certificate P w) (d : Certificate R w)
    (sep : ∀ x, P x → R x → False) : Certificate (fun x => P x ∨ R x) w where
  support x := if P x then c.support x else d.support x
  small x hx := by
    split
    · next h => exact c.small x h
    next h => exact d.small _ (hx.resolve_left h)
  stable x hx y h := by
    by_cases l : P x
    · rw [if_pos l] at h
      obtain ⟨p,e⟩ := c.stable _ l y h
      rw [if_pos p,if_pos l]
      exact ⟨Or.inl p,e⟩
    rw [if_neg l] at h
    obtain ⟨p,e⟩ := d.stable _ (hx.resolve_left l) y h
    rw [if_neg (fun a => sep y a p),if_neg l]
    exact ⟨Or.inr p,e⟩

def Certificate.pair (c : Certificate P u) (d : Certificate Q v) (size : u+v ≤ w) :
    Certificate (fun x : Input (X ⊕ Y) => P (left x) ∧ Q (right x)) w where
  support x := ((c.support (left x)).image Sum.inl) ∪ ((d.support (right x)).image Sum.inr)
  small x hx := by
    refine le_trans (card_union_le _ _) (le_trans ?_ size)
    exact Nat.add_le_add (card_image_le.trans (c.small _ hx.1))
      (card_image_le.trans (d.small _ hx.2))
  stable x hx y h := by
    obtain ⟨a,b⟩ := c.stable _ hx.1 (left y)
      (fun i hi => h _ (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)))
    obtain ⟨g,d⟩ := d.stable _ hx.2 (right y)
      (fun j hj => h _ (mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)))
    rw [b,d]
    exact ⟨⟨a,g⟩,rfl⟩

def guarded (G : Finset Y) (x : Input Y) := Agrees G x (fun _ => true)

def gate (b : Y) (G : Finset Y) (x : Input Y) := x b = false ∧ ¬guarded G x

def gateCert (b : Y) (G : Finset Y) : Certificate (gate b G) (G.card+1) where
  support _ := insert b G
  small _ _ := card_insert_le _ _
  stable x h y agree := by
    refine ⟨⟨(agree _ (mem_insert_self _ _)).trans h.1,fun all => h.2 ?_⟩,rfl⟩
    exact fun i hi => (agree _ (mem_insert_of_mem hi)).symm.trans (all _ hi)

variable [Fintype X] [Fintype Y]

def allCert (Q : Input Y → Prop) : Certificate Q (Fintype.card Y) where
  support _ := univ
  small _ _ := (card_univ).le
  stable _ h _ a := by
    have eq := funext fun i => a i (mem_univ _)
    exact ⟨eq.symm ▸ h,rfl⟩

def liftedCert (X : Type) [DecidableEq X] (Q : Input Y → Prop) :
    Certificate (fun x : Input (X ⊕ Y) => Q (right x)) (Fintype.card Y) where
  support _ := univ.image Sum.inr
  small _ _ := card_image_le.trans (card_univ).le
  stable x h y a := by
    have eq : right y = right x := funext fun i =>
      a _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    exact ⟨eq.symm ▸ h,rfl⟩

theorem reserve_count (b : Y) (G : Finset Y) (out : b ∉ G) :
    mass (fun y : Input Y => y b = true ∧ guarded G y) * 2^(G.card+1) =
      Fintype.card (Input Y) := by
  have f : (fun y : Input Y => y b = true ∧ guarded G y) =
      fun y => Agrees (insert b G) y (fun _ => true) := by
    funext y; apply propext; simp [guarded,Agrees]
  have e := equal_pins (insert b G) (fun _ => true)
  rwa [card_insert_of_not_mem out,← f] at e

theorem half_bit (b : Y) :
    mass (fun y : Input Y => y b = true) * 2 = Fintype.card (Input Y) := by
  simpa [guarded,Agrees] using reserve_count b ∅ (by simp)

theorem guarded_rare (G : Finset Y) : Rare (guarded G) G.card := by
  unfold Rare guarded
  rw [mul_comm,equal_pins]

theorem balance_switch (c : Certificate P u) (b : Y) (G : Finset Y) (out : b ∉ G)
    (fit : u + (G.card+1) ≤ Fintype.card Y) (rare : Rare P (G.card+1)) :
    ∃ f : Input (X ⊕ Y) → Prop,
      Nonempty (Certificate f (Fintype.card Y)) ∧
      mass f * 2 = Fintype.card (Input (X ⊕ Y)) ∧
      ∀ x, P (left x) → ¬guarded G (right x) → f x := by
  let A := fun x : Input (X ⊕ Y) => P (left x) ∧ gate b G (right x)
  let raw : Certificate A (Fintype.card Y) := c.pair (gateCert b G) fit
  let stock := univ.filter fun y : Input Y => y b = true ∧ guarded G y
  let N := Fintype.card (Input X)
  let M := Fintype.card (Input Y)
  obtain ⟨a,eq⟩ := raw.integral
  have sm : stock.card * 2^(G.card+1) = M := by
    have e := reserve_count b G out
    rw [mass_eq (fun y : Input Y => y b = true ∧ guarded G y)] at e
    exact e
  have mpos : 0 < M := Fintype.card_pos
  have npos : 0 < N := Fintype.card_pos
  have cells : mass A = a*N := by
    have e : 2^Fintype.card Y = M := by simp [M,Input,Fintype.card_fun]
    rw [e,cube_prod X Y,←mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_right mpos eq
  have enough : a ≤ stock.card := by
    have above : mass A ≤ mass P * M := by
      unfold A
      rw [mass_prod P (gate b G)]
      exact Nat.mul_le_mul_left _ (card_le_univ _)
    rw [cells] at above
    have strong := (Nat.mul_le_mul_left (2^(G.card+1)) above).trans
      (by rw [←mul_assoc]; exact Nat.mul_le_mul_right M rare : _ ≤ N*M)
    apply Nat.le_of_mul_le_mul_right _ npos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(G.card+1) by positivity)
    refine strong.trans_eq ?_
    rw [← sm]; ac_rfl
  obtain ⟨Z,zsub,zcard⟩ := exists_subset_card_eq enough
  let T := fun y : Input Y => y b = true ∧ y ∉ Z
  have comp : mass T + a = mass (fun y : Input Y => y b = true) := by
    have h := filter_card_add_filter_neg_card_eq_card
      (s := univ.filter fun y : Input Y => y b = true) (fun x => x ∈ Z)
    have inside : ((univ.filter fun y : Input Y => y b = true).filter fun x => x ∈ Z) = Z := by
      ext y
      exact ⟨fun h' => (mem_filter.mp h').2,fun hy => mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (zsub hy)).2.1⟩,hy⟩⟩
    rw [inside,zcard,filter_filter,add_comm] at h
    unfold T
    rw [mass_eq _,mass_eq _]
    exact h
  let R := fun x : Input (X ⊕ Y) => T (right x)
  have mr : mass R = N * mass T := by
    have m0 : mass (fun _ : Input X => True) = N := by simp [mass,N]
    have eqR : (fun x : Input (X ⊕ Y) => True ∧ T (right x)) = R := by
      funext x; exact true_and _
    have e := mass_prod (fun _ : Input X => True) T
    rw [m0,eqR] at e
    exact e
  have sep : ∀ x, A x → R x → False := by
    intro x hx hr
    exact Bool.false_ne_true (hx.2.1.symm.trans hr.1)
  refine ⟨fun x => A x ∨ R x,⟨raw.either (liftedCert X T) sep⟩,?_,?_⟩
  · rw [plus_eq sep,cells,mr,cube_prod X Y,mul_comm a,←mul_add,add_comm a,comp,
      mul_assoc,half_bit]
  intro x hx safe
  cases e : right x b with
  | false => exact Or.inl ⟨hx,e,safe⟩
  | true => exact Or.inr ⟨e,fun mem => safe (mem_filter.mp (zsub mem)).2.2⟩

end Direct.Windows
