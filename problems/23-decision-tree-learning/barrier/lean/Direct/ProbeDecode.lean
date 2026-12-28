import Direct.ProbeCap
import Direct.ProbeRound

/-! The single-test argument with an actual grid graph. The number of
active graph constraints used to witness failure is at most q. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Direct.Probe

variable {M C X I V W J Y : Type} {h p l e u q f g : ℕ}

def passes (obey : W → M → Prop) (L : Finset W) (m : M) : Prop :=
  ∀ j ∈ L, obey j m

def avoids (a : Assignment h) (z : Edge h) : Prop :=
  z.1.1 < z.2.1 → ¬ (a z.1.1 = z.1.2 ∧ a z.2.1 = z.2.2)

/-- Consequence of covering every impossible test with the selected
masks. A common message has to meet all three groups of requirements. -/
def Extends (G : Graph h) (read : M → Assignment h)
    (obey : W → M → Prop) (extra : J → M → Prop) (f g q : ℕ) :=
  ∀ L : Finset W, L.card ≤ f → ∀ S : Finset J, S.card ≤ g →
    ∀ A : Finset (Edge h), A.card ≤ q → (∀ z ∈ A, G z = false) →
      ∃ m, passes obey L m ∧ passes extra S m ∧ ∀ z ∈ A, avoids (read m) z

theorem failed (G : Graph h) (a : Assignment h) (wrong : ¬ Clique G a) :
    ∃ z : Edge h, G z = false ∧ z.1.1 < z.2.1 ∧ a z.1.1 = z.1.2 ∧ a z.2.1 = z.2.2 := by
  unfold Clique at wrong
  push_neg at wrong
  obtain ⟨i,j,lt,bad⟩ := wrong
  exact ⟨((i,a i),(j,a j)),by simpa using bad,lt,rfl,rfl⟩

theorem one_test [NeZero h] [DecidableEq W] (G : Graph h) (read : M → Assignment h)
    (obey : W → M → Prop) (extra : J → M → Prop)
    (cover : Extends G read obey extra f g q)
    (L : Finset W) (S : Finset J) (D : Finset C) (close : M → C → Prop)
    (proposal : C → Assignment h) (why : C → Fin h → Finset W)
    (small : S.card ≤ g) (few : D.card ≤ q)
    (cost : ∀ c i, (why c i).card ≤ l) (room : L.card + q*(l+l) ≤ f)
    (somewhere : ∀ m, passes obey L m → passes extra S m → ∃ c ∈ D, close m c)
    (agree : ∀ m c i, close m c → passes obey (why c i) m →
      read m i = proposal c i) :
    ∃ c ∈ D, Clique G (proposal c) := by
  by_contra! all
  choose! edge absent ordered first last using fun c hc => failed G (proposal c) (all c hc)
  let bill := fun c => why c (edge c).1.1 ∪ why c (edge c).2.1
  have per : ∀ c ∈ D, (bill c).card ≤ l+l := by
    intro c _
    exact (card_union_le _ _).trans (Nat.add_le_add (cost _ _) (cost _ _))
  have enough : (L ∪ D.biUnion bill).card ≤ f := by
    apply le_trans _ room
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left ((card_biUnion_le_card_mul D bill _ per).trans (Nat.mul_le_mul_right _ few)) _
  have missing : ∀ z ∈ D.image edge, G z = false := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    exact absent c hc
  obtain ⟨m,ok,slots,pairs⟩ := cover _ enough S small _ (card_image_le.trans few) missing
  obtain ⟨c,hc,near⟩ := somewhere m (fun j hj => ok j (mem_union_left _ hj)) slots
  have paid : passes obey (bill c) m := fun j hj => ok j (mem_union_right _ (mem_biUnion.mpr ⟨c,hc,hj⟩))
  apply pairs (edge c) (mem_image_of_mem edge hc) (ordered c hc)
  constructor
  · exact (agree m c _ near (fun j hj => paid j (mem_union_left _ hj))).trans (first c hc)
  exact (agree m c _ near (fun j hj => paid j (mem_union_right _ hj))).trans (last c hc)

variable [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype C] [Nonempty V]
    [DecidableEq W] [NeZero h]
variable (F : Fin h → Pencil X I p) (code : M → X → V) (tab : C → X → V)
    (column : Fin h → V → Fin h) (idx : M → C) (obey : W → M → Prop)
    (cert : X → Finset W)

def far (c d : C) := Fintype.card X ≤ 32 * (diff univ (tab c) (tab d)).card

def columns (m : M) (i : Fin h) := column i (code m (F i).center)

omit [Nonempty X] [Fintype C] [Nonempty V] in
theorem far_sym (c d : C) (sep : far tab c d) : far tab d c := by
  have same : diff univ (tab d) (tab c) = diff univ (tab c) (tab d) := by
    ext x
    simp only [diff,mem_filter,mem_univ,true_and,ne_comm]
  simpa only [far,same] using sep

omit [Fintype C] [Nonempty V] in
theorem far_irr (c : C) : ¬ far tab c c := by
  simp [far,diff,Fintype.card_pos]

variable (H : J → (X → V) → Y) (read : J → Finset X) (mask : Finset (J × Y))

def extra (j : J) (m : M) : Prop := (j, H j (code m)) ∈ mask

def project (j : J) (c : C) := H j (tab c)

omit [Nonempty X] [Fintype X] [Fintype C] [Nonempty V] [Fintype J] [Nonempty J] in
theorem keep {a : ℕ} (locality : ∀ j Y Z, (∀ x ∈ read j, Y x = Z x) → H j Y = H j Z)
    (few : ∀ j, (read j).card ≤ a) (size : ∀ x, (cert x).card ≤ l)
    (witness : ∀ m x, passes obey (cert x) m → code m x = tab (idx m) x)
    (S : Finset J) :
    ∃ L : Finset W, L.card ≤ S.card * (a*l) ∧
      ∀ m, passes obey L m → passes (extra code H mask) S m →
        Sieve.alive (project tab H) mask S (idx m) := by
  let pay := fun j => (read j).biUnion cert
  refine ⟨S.biUnion pay,card_biUnion_le_card_mul S pay _ ?_,?_⟩
  · intro j _; exact (card_biUnion_le_card_mul _ _ l (fun x _ => size x)).trans (Nat.mul_le_mul_right _ (few j))
  intro m sat valid j hj
  have yes := valid j hj
  unfold extra at yes
  have eq : H j (code m) = project tab H j (idx m) := by
    apply locality
    intro x hx
    apply witness
    intro i hi
    exact sat i (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨x,hx,hi⟩⟩)
  rwa [← eq]

/- A single list of at most q assignments works for every graph
on which the selected masks extend on small tests. Neither the list
nor the selection of the point witnesses needs to know the graph. -/

theorem common_list {a : ℕ} (large : 4 ≤ p)
    (distance : ∀ i, distanceOnLines (F i) code)
    (small : Fintype.card C < 2^e)
    (locality : ∀ j Y Z, (∀ x ∈ read j, Y x = Z x) → H j Y = H j Z)
    (few : ∀ j, (read j).card ≤ a) (size : ∀ x, (cert x).card ≤ l)
    (witness : ∀ m x, passes obey (cert x) m → code m x = tab (idx m) x)
    (hu : 0 < u)
    (loss : ∀ v : Fin (q+1) → C, Sieve.separated (far tab) v →
      Fintype.card J*(q+1)+u*mask.card ≤ u*(Sieve.used (project tab H) v).card)
    (room : u*e*(a*l) + q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))) ≤ f)
    (slots : u*e ≤ g) :
    ∃ L : Finset (Assignment h), L.card ≤ q ∧
      ∀ G : Graph h, Extends G (columns F code column) obey (extra code H mask) f g q →
        ∃ w ∈ L, Clique G w := by
  obtain ⟨S,D,short,card,_,near⟩ := Sieve.clusters (project tab H) mask (far tab)
    (far_sym tab) (far_irr tab) hu small loss
  obtain ⟨L,paid,stays⟩ := keep code tab idx obey cert H read mask locality few size witness S
  choose why val cost force using fun c (i : Fin h) => round (F i) tab code large
    (distance i) small c idx obey cert size witness
  let answer := fun c i => column i (val c i)
  let close := fun m c => ¬far tab (idx m) c
  refine ⟨D.image answer,card_image_le.trans card,?_⟩
  intro G all
  have holds : ∀ m c i, close m c → passes obey (why c i) m →
      columns F code column m i = answer c i := by
    intro m c i same ok
    exact congrArg (column i) (force c i m (lt_of_not_ge same) ok)
  have budget := (Nat.add_le_add_right (paid.trans (Nat.mul_le_mul_right _ short))
    (q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))))).trans room
  obtain ⟨c,hc,found⟩ := one_test G _ _ _ all L S D close answer why (short.trans slots) card cost budget
    (fun m h t => near (idx m) (stays m h t)) holds
  exact ⟨answer c, mem_image_of_mem _ hc, found⟩

end Direct.Probe
