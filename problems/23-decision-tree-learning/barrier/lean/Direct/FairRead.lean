import Barrier.Cube

/-!
A finite plan reads Boolean inputs and may return a structured answer.
Binding the next plan to the previous answer permits full adaptivity.
At Boolean output the plan compiles to an ordinary tree, with depths
and leaves measured directly on the compiled syntax.
-/
open UniformBarrier
noncomputable section
namespace Direct.Read
set_option maxHeartbeats 1500000

inductive Can (I : Type) : {A : Type} → (Input I → A) → ℕ → Prop where
  | pure {A : Type} (a : A) : Can I (fun _ => a) 0
  | read (i : I) : Can I (fun x => x i) 1
  | bind {A B : Type} {u : Input I → A} {v : A → Input I → B} {k l : ℕ}
      (first : Can I u k) (thenDo : ∀ a, Can I (v a) l) :
      Can I (fun x => v (u x) x) (k+l)
  | pad {A : Type} {u : Input I → A} {k l : ℕ} (p : Can I u k) (h : k ≤ l) :
      Can I u l

variable {I J A B : Type} {k l : ℕ} {f : Input I → A}

theorem Can.const (a : A) (k : ℕ) : Can I (fun _ => a) k :=
  (Can.pure a).pad (Nat.zero_le _)

theorem Can.map (h : Can I f k) (g : A → B) : Can I (fun x => g (f x)) k :=
  Can.bind (v := fun a _ => g a) h (fun _ => Can.pure _)

theorem Can.pull (h : Can I f k) (y : Input J → Input I)
    (hc : ∀ i, Can J (fun x => y x i) l) :
    Can J (fun x => f (y x)) (k*l) := by
  induction h with
  | pure a => exact Can.const _ _
  | read i => simpa only [one_mul] using hc i
  | pad _ h ih => exact ih.pad (Nat.mul_le_mul_right _ h)
  | @bind A B u v k k' _ _ ih it =>
    rw [Nat.add_mul]
    exact Can.bind (v := fun a x => v a (y x)) ih it

theorem Can.reindex (h : Can I f k) (s : I → J) :
    Can J (fun x => f (fun i => x (s i))) k := by
  simpa only [mul_one] using h.pull (fun x i => x (s i)) (l := 1) (fun _ => Can.read _)

theorem Can.batch {m : ℕ} (g : Input I → Fin m → A)
    (one : ∀ i, Can I (fun x => g x i) k) : Can I g (m*k) := by
  induction m with
  | zero =>
    let z := g (fun _ => false)
    have he : g = (fun _ => z) := by funext x i; exact Fin.elim0 i
    rw [he]
    exact Can.const _ _
  | succ m ih =>
    have first := one 0
    have tail := ih (fun x i => g x i.succ) (fun i => one i.succ)
    have both := Can.bind (v := fun a x => Fin.cons (α := fun _ => A) a (fun i : Fin m => g x i.succ))
      first (fun a => tail.map (fun t => Fin.cons (α := fun _ => A) a t))
    rw [Nat.succ_mul,add_comm (m*k) k]
    have he : (fun x => Fin.cons (α := fun _ => A) (g x 0) (fun i : Fin m => g x i.succ)) = g := by
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simpa only [he] using both

def height : UniformBarrier.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ t u => max (height t) (height u) + 1

theorem leaves_height (T : UniformBarrier.Tree I) : T.leaves ≤ 2^height T := by
  induction T with
  | leaf => simp [height,UniformBarrier.Tree.leaves]
  | ask i t u ht hu =>
    rw [height,UniformBarrier.Tree.leaves,pow_succ,mul_two]
    exact Nat.add_le_add
      (ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)))
      (hu.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _)))

theorem Can.compile (h : Can I f k) (finish : A → UniformBarrier.Tree I)
    (hle : ∀ a, height (finish a) ≤ l) :
    ∃ t : UniformBarrier.Tree I, height t ≤ k+l ∧
      ∀ x, t.run x = (finish (f x)).run x := by
  induction h generalizing l with
  | pure a => exact ⟨finish a,by simpa using hle a,fun _ => rfl⟩
  | read i =>
    refine ⟨.ask i (finish false) (finish true),?_,?_⟩
    · rw [height,add_comm 1]; exact Nat.add_le_add_right (max_le (hle _) (hle _)) _
    intro x
    rw [UniformBarrier.Tree.run]
    cases e : x i <;> simp [e]
  | pad _ h ih =>
    obtain ⟨t,low,e⟩ := ih finish hle
    exact ⟨t,by omega,e⟩
  | @bind A B u v k k' _ _ ih it =>
    choose trees bound result using fun a => it a finish hle
    obtain ⟨t,low,e⟩ := ih trees bound
    exact ⟨t,by omega,fun x => (e x).trans (result (u x) x)⟩

theorem Can.tree {g : Input I → Bool} (h : Can I g k) :
    ∃ t : UniformBarrier.Tree I, (height t ≤ k ∧ t.leaves ≤ 2^k) ∧
      ∀ x, t.run x = g x := by
  obtain ⟨t,b,e⟩ := h.compile (l := 0) UniformBarrier.Tree.leaf (fun _ => le_rfl)
  exact ⟨t,⟨b,(leaves_height t).trans (Nat.pow_le_pow_right (by decide) b)⟩,e⟩

end Direct.Read
