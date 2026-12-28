import Monotone.SelectorJoin

/-! Assemble an ordinary tree from a budgeted refinement. Empty
branches disappear before attaching child trees. -/
namespace CubeTree.Port
open Tree Finset Direction Cone

variable {C I J : Type}

def attach (C : Type) : Tree J → Tree (C ⊕ J)
| .leaf c => .leaf c
| .ask j l r => .ask (.inr j) (attach C l) (attach C r)

theorem attach_leaves (t : Tree J) : (attach C t).leaves = t.leaves := by
  induction t with
  | leaf c => rfl
  | ask j l r a b => simp only [attach,leaves,a,b]

theorem attach_eval (t : Tree J) (x : C → Bool) (y : J → Bool) :
    (attach C t).eval (Sum.elim x y) = t.eval y := by
  induction t with
  | leaf c => rfl
  | ask j l r a b => simp [attach,Tree.eval,a,b]

def varies (A : Finset C) (S : Set (C → Bool)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ j ∉ A, x j = y j

def realizes (L : Labels C I) (g : I → Tree J) (S : Set (C → Bool)) (k : ℕ) : Prop :=
  ∃ t : Tree (C ⊕ J), t.leaves ≤ k ∧
    ∀ x ∈ S, ∀ y, t.eval (Sum.elim x y) = answer (L x) (fun i => (g i).eval y)

theorem allow {L : Labels C I} {g : I → Tree J} {S : Set (C → Bool)} {k d : ℕ}
    (h : realizes L g S k) (lim : k ≤ d) : realizes L g S d := by
  obtain ⟨t,le,ok⟩ := h
  exact ⟨t,le.trans lim,ok⟩

theorem silent {b : Bool} {L : Labels C I} {w : I → ℕ} {S : Set (C → Bool)}
    {k : ℕ} (t : Cover b L w S k) (h : k = 0) :
    ∀ x ∈ S, answer (L x) (fun _ => b) ≠ b := by
  induction t with
  | finish z ok paid _ =>
    intro x hx e
    have := paid ((ok x hx).symm.trans e)
    omega
  | test j _ _ cap left right =>
    intro x hx
    cases e : x j
    · exact left (by omega) x ⟨hx,e⟩
    · exact right (by omega) x ⟨hx,e⟩

theorem constant_exit {b : Bool} {L : Labels C I} {S : Set (C → Bool)}
    (g : I → Tree J) (miss : ∀ x ∈ S, answer (L x) (fun _ => b) ≠ b) :
    realizes L g S 1 := by
  refine ⟨.leaf (!b),le_rfl,?_⟩
  intro x hx y
  have e := miss x hx
  cases z : L x with
  | inr i => simp [answer,z] at e
  | inl c => cases c <;> cases b <;> simp_all [Tree.eval,answer]

theorem divide [DecidableEq C] {A : Finset C} {S : Set (C → Bool)}
    (h : varies A S) (j : C) (b : Bool) : varies (A.erase j) (region S j b) := by
  intro x hx y hy i out
  by_cases e : i = j
  · subst i; exact hx.2.trans hy.2.symm
  · exact h x hx.1 y hy.1 i (fun hi => out (mem_erase.mpr ⟨e,hi⟩))

theorem exit_count (q K k a b : ℕ) (cap : a+b ≤ k) (pos : 1 ≤ k) (p : 1 ≤ K) :
    max 1 ((q+K)*a) + max 1 ((q+K)*b) ≤ (q+1+K)*k := by
  have h := Nat.mul_le_mul_left (q+K) cap
  rw [Nat.mul_add] at h
  rw [show (q+1+K)*k = (q+K)*k+k by ring]
  by_cases e : k = 1
  · subst k
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega
  · omega

def terminal (b : Bool) (L : Labels C I) (w : I → ℕ) (g : I → Tree J)
    (U : Set (C → Bool)) (K : ℕ) :=
  ∀ S : Set (C → Bool), S ⊆ U → closed S → ∀ d : ℕ, 1 ≤ d →
    (∀ x ∈ S, answer (L x) (fun _ => b) = b) →
    (∀ x ∈ S, ∀ i, L x = .inr i → w i ≤ d) → realizes L g S (K*d)

/-- Restrict a derivation to the actual control subcube as it is used. -/
theorem traverse {b : Bool} {L : Labels C I} {w : I → ℕ} {g : I → Tree J}
    {U V S : Set (C → Bool)} {K k : ℕ} {A : Finset C}
    (hi : Cover b L w V k) (base : S ⊆ U) (inc : S ⊆ V)
    (h : closed S) (scope : varies A S)
    (pos : 1 ≤ K) (endgame : terminal b L w g U K) :
    realizes L g S (max 1 ((A.card+K)*k)) := by
  classical
  induction hi generalizing S A with
  | @finish V k z ok paid pay =>
    by_cases e : z = b
    · refine allow (endgame S base h k (paid e)
        (fun x hx => (ok x (inc hx)).trans e) (fun x hx => pay x (inc hx))) ?_
      exact (Nat.mul_le_mul_right k (Nat.le_add_left _ _)).trans (le_max_right _ _)
    · apply allow (constant_exit (b := b) g ?_) (le_max_left _ _)
      exact fun x hx eq => e ((ok x (inc hx)).symm.trans eq)
  | @test V k l r j u v cap left right =>
    by_cases dead : k = 0
    · have off := silent (Cover.test j u v cap) dead
      exact allow (constant_exit (b := b) g (fun x hx => off x (inc hx))) (le_max_left _ _)
    have paid : 1 ≤ k := by omega
    by_cases miss : j ∉ A
    · have same : ∃ c, ∀ x ∈ S, x j = c := by
        by_cases ne : S.Nonempty
        · obtain ⟨x,hx⟩ := ne
          exact ⟨x j,fun y hy => scope y hy x hx j miss⟩
        · exact ⟨false,fun x hx => (ne ⟨x,hx⟩).elim⟩
      obtain ⟨c,fixed⟩ := same
      cases c
      · exact allow (left base (fun x hx => ⟨inc hx, fixed x hx⟩) h scope)
          (max_le_max le_rfl (Nat.mul_le_mul_left _ (by omega)))
      · exact allow (right base (fun x hx => ⟨inc hx, fixed x hx⟩) h scope)
          (max_le_max le_rfl (Nat.mul_le_mul_left _ (by omega)))
    obtain ⟨t1,c1,f1⟩ := left (S := region S j false) (fun _ hx => base hx.1)
      (fun _ hx => ⟨inc hx.1,hx.2⟩) (down h j false) (divide scope j false)
    obtain ⟨t2,c2,f2⟩ := right (S := region S j true) (fun _ hx => base hx.1)
      (fun _ hx => ⟨inc hx.1,hx.2⟩) (down h j true) (divide scope j true)
    refine ⟨.ask (.inl j) t1 t2,?_,?_⟩
    · rw [leaves]
      have lim := exit_count (A.erase j).card K k l r cap paid pos
      have card := card_erase_add_one (show j ∈ A from not_not.mp miss)
      rw [card] at lim
      exact ((Nat.add_le_add c1 c2).trans lim).trans (le_max_right _ _)
    · intro x hx y
      cases e : x j
      · simpa [Tree.eval,e] using f1 x ⟨hx,e⟩ y
      · simpa [Tree.eval,e] using f2 x ⟨hx,e⟩ y

theorem final_stage {L : Labels C I} (up : Up L) {U : Set (C → Bool)}
    {a K : ℕ} (p : 1 ≤ a) (pos : 1 ≤ K) {w v : I → ℕ} {g : I → Tree J}
    (lo : ∀ x ∈ U, answer (L x) (fun _ => false) = false)
    (bill : ∀ x ∈ U, ∀ i, L x = .inr i → w i ≤ a)
    (sized : ∀ i, (g i).leaves ≤ K*(w i*v i)) :
    terminal true L v g U (K*a) := by
  intro S sub h d hd yes pay
  have no (x) (hx : x ∈ S) := lo x (sub hx)
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    cases e : L x with
    | inl z =>
      have m : z = false := by simpa [e,answer] using no x hx
      have n : z = true := by simpa [e,answer] using yes x hx
      exact (Bool.false_ne_true (m.symm.trans n)).elim
    | inr i =>
      refine ⟨attach C (g i),?_,?_⟩
      · rw [attach_leaves,Nat.mul_assoc]
        exact (sized i).trans (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (bill x (sub hx) i e) (pay x hx i e)))
      · intro z hz y
        simp [attach_eval, fixed_label up h no yes hx e z hz, answer]
  · refine ⟨.leaf false, ?_, fun x hx => (ne ⟨x,hx⟩).elim⟩
    exact Nat.mul_pos (Nat.mul_pos pos p) hd

theorem two_trees [Fintype C] {L : Labels C I} (up : Up L)
    {w v : I → ℕ} {g : I → Tree J} {a d K : ℕ}
    (lower : Cover false L w Set.univ a) (upper : Cover true L v Set.univ d)
    (lo : 1 ≤ a) (hi : 1 ≤ d) (pos : 1 ≤ K)
    (sized : ∀ i, (g i).leaves ≤ K*(w i*v i)) :
    realizes L g Set.univ ((2*Fintype.card C+K)*(a*d)) := by
  classical
  have finish : terminal false L w g Set.univ ((Fintype.card C+K)*d) := by
    intro S _ h m one eq bill
    have p : 1 ≤ K*m := Nat.mul_pos pos one
    apply allow (traverse (S := S) (A := univ) upper (fun _ e => e)
      (fun _ _ => Set.mem_univ _) h (fun _ _ _ _ j out => (out (mem_univ j)).elim)
      p (final_stage up one pos eq bill sized))
    rw [card_univ]
    apply max_le
    · exact Nat.mul_pos (Nat.mul_pos (pos.trans (Nat.le_add_left _ _)) hi) one
    · have le : Fintype.card C + K*m ≤ (Fintype.card C + K)*m := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ one) _
      refine (Nat.mul_le_mul_right d le).trans ?_
      exact le_of_eq (by ring)
  have p : 1 ≤ (Fintype.card C+K)*d := Nat.mul_pos (pos.trans (Nat.le_add_left _ _)) hi
  apply allow (traverse (S := Set.univ) (A := univ) lower (fun _ e => e)
    (fun _ e => e) (fun _ _ _ _ => Set.mem_univ _)
    (fun _ _ _ _ j out => (out (mem_univ j)).elim) p finish)
  rw [card_univ]
  apply max_le
  · exact Nat.mul_pos (pos.trans (Nat.le_add_left _ _)) (Nat.mul_pos lo hi)
  · have lt := Nat.le_mul_of_pos_right (Fintype.card C) hi
    calc
      _ ≤ (Fintype.card C*d + (Fintype.card C+K)*d)*a :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right lt _)
      _ = _ := by ring

/-- Both directional comparator trees may interleave the raw bits of all
blocks in different orders. The resulting bound includes constant exits. -/
theorem ordered_tree [DecidableEq I] [Fintype C] {L : Labels C I} (up : Up L)
    {F : I → Partial J} (fit : ∀ i, Slot.fits (F i)) (live : ∀ i b, has (F i) b)
    (u v : Tree (C ⊕ (I × J))) (lo : compare L Set.univ F u)
    (hi : compare L Set.univ F v)
    (pa : 1 ≤ Direction.count false u) (pb : 1 ≤ Direction.count true v)
    (g : I → Tree (I × J)) (K : ℕ) (pos : 1 ≤ K)
    (plans : ∀ i, (g i).leaves ≤ K*(price false (F i)*price true (F i))) :
    ∃ t : Tree (C ⊕ (I × J)),
      t.leaves ≤ (2*Fintype.card C+K)*(Direction.count false u * Direction.count true v) ∧
      ∀ x y, t.eval (Sum.elim x y) = answer (L x) (fun i => (g i).eval y) := by
  obtain ⟨t,cost,good⟩ := two_trees up
    (simulate false u lo fit (fun i => live i false))
    (simulate true v hi fit (fun i => live i true)) pa pb pos (g := g) plans
  exact ⟨t,cost,fun x => good x (Set.mem_univ _)⟩

end CubeTree.Port
