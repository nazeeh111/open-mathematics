import Direct.FanSideEval
import Direct.FanFloor

/-! Lifting the complex probes to the pure blocks of a signed formula. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

/-- true indexes OR blocks and literals. false indexes AND blocks
with at least two literals. -/
def pureBlock (high : Input I) (b : Bool) (t : DT I) : Prop :=
  ∃ l : List I, l.Nodup ∧ (if b then 1 else 2) ≤ l.length ∧ t = side high b l

theorem block_ok {high : Input I} {b : Bool} {t : DT I} (h : pureBlock high b t) :
    fresh t ∧ (∀ x, count high x t = fee b (t.run x)) := by
  obtain ⟨l,n,_,rfl⟩ := h
  exact ⟨side_fresh high b n,fun _ => one_charge _ _ _ _⟩

def payment (z : ℂ) : Prop := safe z ∨ ∃ x, safe x ∧ z = x^2

theorem general_words {b : Bool} {high : Input I} {ts : List (DT I)} {xs : List ℂ}
    (blocks : ∀ t ∈ ts, pureBlock high b t)
    (size : ts.length = xs.length)
    (cover : ∀ x ∈ xs, if b then safe x else payment x) :
    List.Forall₂ hits ts xs := by
  induction ts generalizing xs with
  | nil =>
    have u : xs = [] := List.length_eq_zero_iff.mp size.symm
    rw [u]
    exact .nil
  | cons t ts ih =>
    cases xs with
    | nil => simp at size
    | cons z zs =>
      refine .cons ?_ (ih (fun a ha => blocks a (List.mem_cons_of_mem _ ha))
        (Nat.succ.inj size) (fun a ha => cover a (List.mem_cons_of_mem _ ha)))
      obtain ⟨l,n,len,rfl⟩ := blocks t List.mem_cons_self
      have hz := cover z List.mem_cons_self
      cases b
      · change 2 ≤ l.length at len
        change payment z at hz
        rcases hz with ok|⟨x,ok,rfl⟩
        · exact side_image high false (by omega) n ok
        exact square_image high len n ok
      exact side_image high true len n hz

theorem board_parts {s a : ℕ} {zs : List ℂ} (h : board s a zs) :
    ∃ l r : List ℂ, zs = l++r ∧ s = l.length + r.length ∧ r.length ≤ a ∧
    (∀ z ∈ l, safe z) ∧ (∀ z ∈ r, payment z) := by
  rcases h with ⟨len,l,r,rfl,t,u,v⟩|⟨n,x,rfl,b,p,rfl⟩
  · refine ⟨l,r,rfl,by simpa using len.symm,t,
      fun z hz => finite_safe (u z hz),fun z hz => .inr ⟨tip,tip_safe,v z hz⟩⟩
  have hx : safe x := by rcases p with rfl|rfl;exact tip_safe;exact safe_flip tip_safe
  refine ⟨List.replicate n 0 ++ [x],[x^2],by rw [List.append_assoc];rfl,
    by simp,b,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with v|v
    · rw [(List.mem_replicate.mp v).2]
      exact safe_zero
    rwa [List.mem_singleton.mp v]
  exact fun _ eq => .inr ⟨x,hx,List.mem_singleton.mp eq⟩

omit [DecidableEq I] in
theorem append_hits {xs ys : List (DT I)} {u v : List ℂ}
    (one : List.Forall₂ hits xs u) (two : List.Forall₂ hits ys v) :
    List.Forall₂ hits (xs++ys) (u++v) := by
  induction one with
  | nil => exact two
  | cons h _ ih => exact .cons h ih

theorem on_board {high : Input I} {os asides : List (DT I)} {zs : List ℂ}
    (ho : ∀ t ∈ os, pureBlock high true t)
    (ha : ∀ t ∈ asides, pureBlock high false t)
    (h : board (os.length + asides.length) asides.length zs) :
    List.Forall₂ hits (os ++ asides) zs := by
  obtain ⟨l,r,rfl,len,b,raw1,raw2⟩ := board_parts h
  have enough : os.length ≤ l.length := by omega
  have hp : (l.take os.length).length = os.length := by
    rw [List.length_take,min_eq_left enough]
  have len2 : asides.length = (l.drop os.length ++ r).length := by
    rw [List.length_append,List.length_drop];omega
  have one := general_words ho hp.symm (fun x hx =>
    raw1 x (List.mem_of_mem_take hx))
  have two : List.Forall₂ hits asides (l.drop os.length ++ r) := by
    refine general_words ha len2 ?_
    intro x hx
    change payment x
    rcases List.mem_append.mp hx with a|a
    · exact .inl (raw1 x (List.mem_of_mem_drop a))
    exact raw2 x a
  simpa only [← List.append_assoc,List.take_append_drop] using append_hits one two

end Direct.Fan
