import Direct.BinaryDifference

/-!
Finite adaptive oracle access. A program is fixed before seeing f.
The height is a worst-case query count, including failed transcripts.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Oracle

inductive Program (I A : Type) where
  | stop : A → Program I A
  | ask : Input I → (Bool → Program I A) → Program I A

variable {I A B : Type} {u v : ℕ}

def Program.run (f : Fn I) : Program I A → A
  | .stop a => a
  | .ask x next => (next (f x)).run f

def Program.cost : Program I A → ℕ
  | .stop _ => 0
  | .ask _ next => 1 + max (next false).cost (next true).cost

def Program.bind (p : Program I A) (k : A → Program I B) : Program I B :=
  match p with
  | .stop a => k a
  | .ask x next => .ask x (fun b => (next b).bind k)

theorem Program.run_bind (p : Program I A) (k : A → Program I B) (f : Fn I) :
    (p.bind k).run f = (k (p.run f)).run f := by
  induction p with
  | stop => rfl
  | ask x next ih => simpa only [bind,run] using ih (f x)

theorem Program.cost_bind (p : Program I A) (k : A → Program I B) (c : ∀ a, (k a).cost ≤ v) :
    (p.bind k).cost ≤ p.cost + v := by
  induction p with
  | stop a => simpa [bind,cost] using c a
  | ask x next ih =>
    simp only [bind,cost]
    have l := ih false
    have r := ih true
    omega

def Program.sim (p : Program I A) (h : Input I → Program I Bool) : Program I A :=
  match p with
  | .stop a => .stop a
  | .ask x next => (h x).bind (fun b => (next b).sim h)

theorem Program.sim_run (p : Program I A) (h : Input I → Program I Bool) (f : Fn I) :
    (p.sim h).run f = p.run (fun x => (h x).run f) := by
  induction p with
  | stop => rfl
  | ask x next ih => simp only [sim,run,run_bind,ih]

theorem Program.sim_cost (p : Program I A) (h : Input I → Program I Bool)
    (c : ∀ x, (h x).cost ≤ v) : (p.sim h).cost ≤ v*p.cost := by
  induction p with
  | stop => simp [sim,cost]
  | ask x next ih =>
    rw [sim,cost,mul_add,mul_one]
    apply (cost_bind _ _ ?_).trans (Nat.add_le_add_right (c x) _)
    intro b
    exact (ih b).trans (Nat.mul_le_mul_left _ (by cases b <;> simp))

def Reads (u : ℕ) (F : Fn I → A) : Prop :=
  ∃ p : Program I A, p.cost ≤ u ∧ ∀ f, p.run f = F f

namespace Reads
variable {F : Fn I → A}

theorem more (h : Reads u F) (hu : u ≤ v) : Reads v F := by
  obtain ⟨p,s,t⟩ := h
  exact ⟨p,s.trans hu,t⟩

theorem only (a : A) : Reads (I := I) u (fun _ => a) :=
  ⟨.stop a,Nat.zero_le _,fun _ => rfl⟩

theorem query (x : Input I) : Reads 1 (fun f => f x) :=
  ⟨.ask x (fun b => .stop b),by simp [Program.cost],fun _ => rfl⟩

theorem follow (G : A → Fn I → B) (h : Reads u F)
    (r : ∀ a, Reads v (G a)) :
    Reads (u+v) (fun f => G (F f) f) := by
  obtain ⟨p,s,t⟩ := h
  choose k bound eq using r
  exact ⟨p.bind k,(p.cost_bind k bound).trans (Nat.add_le_add_right s _),
    fun f => by rw [Program.run_bind,t,eq]⟩

theorem map (g : A → B) (h : Reads u F) :
    Reads u (fun f => g (F f)) := by
  simpa only [Nat.add_zero] using follow (fun a _ => g a) h (fun a => only (u := 0) _)

theorem transform (g : Fn I → Fn I) (h : Reads u F)
    (r : ∀ x, Reads v (fun f => g f x)) :
    Reads (v*u) (fun f => F (g f)) := by
  obtain ⟨p,s,t⟩ := h
  choose k bound eq using r
  refine ⟨p.sim k,(p.sim_cost k bound).trans (Nat.mul_le_mul_left _ s),?_⟩
  intro f
  rw [Program.sim_run,t]
  exact congrArg F (funext (fun x => eq x f))

theorem difference [DecidableEq I] (h : Reads u F) (i : I) :
    Reads (2*u) (fun f => F (diff f i)) := by
  refine transform (fun f => diff f i) h ?_
  intro x
  exact follow (fun b f => b ^^ f (turn i x)) (query x)
    (fun b => map (fun c => b ^^ c) (query (turn i x)))

theorem restrict [DecidableEq I] (h : Reads u F) (S : Finset I) (y : Input I) :
    Reads u (fun f => F (pin S y f)) := by
  simpa only [one_mul] using transform (fun f => pin S y f) h
    (fun x => query (fixBits S y x))

theorem collect {J : Type} [Fintype J] [DecidableEq J] (g : J → Fn I → A)
    (each : ∀ j, Reads u (g j)) (a : A) :
    Reads (Fintype.card J * u) (fun f j => g j f) := by
  have pick : ∀ S : Finset J, Reads (S.card * u) (fun f j => if j ∈ S then g j f else a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using only (I := I) (u := 0) (fun _ : J => a)
    | @insert i S hi ih =>
      have h := follow (fun b f j => if j = i then b else if j ∈ S then g j f else a)
        (each i) (fun b => map (fun k j => if j = i then b else k j) ih)
      rw [card_insert_of_not_mem hi,Nat.succ_mul,add_comm]
      convert h using 1
      funext f j
      by_cases e : j = i <;> simp [e]
  simpa using pick univ

end Reads
end Direct.Oracle
