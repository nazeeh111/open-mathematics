import Counts
import Discrepancy
import Progress

namespace Avoidance

variable {S A : Type} [DecidableEq S]

def run (δ : S → A → S) (x : S) (u : List A) := u.foldl δ x

omit [DecidableEq S] in
@[simp] theorem run_app (δ : S → A → S) (x : S) (u v : List A) :
    run δ x (u ++ v) = run δ (run δ x u) v := List.foldl_append

/-- The prefix p puts every state in one of two disjoint lists.
    Only the outside list D needs uniform mixing. -/
structure Frame (δ : S → A → S) (Q P D : List S) (p : List A)
    (q : S) (G : List (List A)) : Prop where
  all : ∀ x, x ∈ Q
  qt : q ∈ P
  clean : P.Nodup
  disjoint : ∀ x ∈ D, x ∉ P
  project : ∀ x, run δ x p ∈ P ∨ run δ x p ∈ D
  outside : ∃ x, run δ x p ∈ D
  plen : p.length ≤ Q.length
  size : D.length ≤ Q.length
  isolate : ∀ y ∈ P, ∃ z : List A, z.length ≤ Q.length ∧
    ∀ x, x ∈ P ∨ x ∈ D → (run δ x z = q ↔ x = y)
  glen : ∀ g ∈ G, g.length ≤ Q.length
  stays : ∀ g ∈ G, ∀ x ∈ P, run δ x g ∈ P
  uniform : ∀ x ∈ D, (G.map (run δ x)).Perm D

variable {δ : S → A → S} {Q P D : List S} {p : List A} {q : S} {G : List (List A)}

def pre (δ : S → A → S) (B : List S) (q : S) (v : List A) :=
  count B (fun x => test (run δ x v) q)

def entry (δ : S → A → S) (B P : List S) (v : List A) :=
  count B (fun x => if run δ x v ∈ P then 1 else 0)

def exits (δ : S → A → S) (B P : List S) (v : List A) :=
  count B (fun x => if run δ x v ∈ P then 0 else 1)

theorem balance (δ : S → A → S) (B P : List S) (v : List A) :
    entry δ B P v + exits δ B P v = B.length := by
  unfold entry exits
  rw [← count_add]
  calc
    _ = count B (fun _ => 1) := count_congr (by intro x _; split <;> rfl)
    _ = _ := by rw [count_const,Nat.mul_one]

theorem entry_sum (δ : S → A → S) (B : List S) (v : List A) (nd : P.Nodup) :
    count P (fun y => pre δ B y v) = entry δ B P v := by
  unfold pre entry
  rw [count_swap P B (fun y x => test (run δ x v) y)]
  exact count_congr fun x _ => count_test P nd _

theorem pre_le (δ : S → A → S) (B : List S) (q : S) (v : List A) :
    pre δ B q v ≤ B.length := by
  have h : pre δ B q v ≤ count B (fun _ => 1) :=
    count_le (by intro x _; unfold test; split <;> omega)
  rw [count_const,Nat.mul_one] at h
  exact h

theorem pre_zero (δ : S → A → S) (B : List S) (q : S) (v : List A) :
    pre δ B q v = 0 ↔ ∀ x ∈ B, run δ x v ≠ q :=
  count_miss (fun x => run δ x v) q

theorem obs (δ : S → A → S) (B : List S) (q : S) (u p : List A) :
    total B (fun x => (test (run δ (u.foldl δ x) p) q : Int)) =
    (pre δ B q (u ++ p) : Int) := by
  induction B with
  | nil => rfl
  | cons x B ih =>
    simp only [total, List.map_cons,List.sum_cons,pre,count_cons,Int.natCast_add,
      run_app] at ih ⊢
    rw [ih]
    rfl

namespace Frame

variable (F : Frame δ Q P D p q G)
include F

omit [DecidableEq S] in
theorem length_eq : G.length = D.length := by
  obtain ⟨x,hx⟩ := F.outside
  simpa only [List.length_map] using (F.uniform _ hx).length_eq

omit [DecidableEq S] in
theorem positive : 0 < D.length := by
  obtain ⟨x,hx⟩ := F.outside
  exact List.length_pos_of_mem hx

theorem short_difference (B : List S) (b : Nat) (pos : 0 < b)
    (reach : ∀ x y, ∃ w, run δ x w = y)
    (sync : ∃ w y, ∀ x, run δ x w = y) :
    ∃ u : List A, u.length ≤ Q.length ∧ pre δ B q (u ++ p) ≠ b := by
  obtain ⟨x,hx⟩ := F.outside
  obtain ⟨w,y,wy⟩ := sync
  obtain ⟨v,vy⟩ := reach y x
  have miss : pre δ B q ((w ++ v) ++ p) = 0 := by
    apply (pre_zero ..).mpr
    intro z _
    rw [run_app,run_app,wy,vy]
    exact fun e => F.disjoint _ hx (e.symm ▸ F.qt)
  have event : ∃ u : List A,
      total B (fun z => (test (run δ (u.foldl δ z) p) q : Int)) ≠ b := by
    refine ⟨w++v,?_⟩
    rw [obs,miss]
    omega
  obtain ⟨u,l,h,_⟩ := discrepancy δ Q B F.all b
    (fun z => (test (run δ z p) q : Int)) event
  refine ⟨u,l,?_⟩
  rw [obs] at h
  omega

theorem escaping (reach : ∀ x y, ∃ w, run δ x w = y) :
    ∃ u : List A, u.length ≤ Q.length ∧ 0 < exits δ P P (u ++ p) := by
  obtain ⟨x,hx⟩ := F.outside
  obtain ⟨z,hz⟩ := reach q x
  let value := fun y => if run δ y p ∈ P then (0 : Int) else 1
  have event : ∃ w : List A, total [q] (fun y => value (w.foldl δ y)) ≠ (0 : Nat) := by
    refine ⟨z,?_⟩
    change total [q] (fun y => value (run δ y z)) ≠ _
    simp [total,value,hz,F.disjoint _ hx]
  obtain ⟨u,l,h,_⟩ := discrepancy δ Q [q] F.all 0 value event
  refine ⟨u,l,?_⟩
  have n : run δ q (u ++ p) ∉ P := by
    rw [run_app]
    intro e
    change total [q] (fun y => value (run δ y u)) ≠ _ at h
    simp [total,value,e] at h
  apply Nat.pos_of_ne_zero
  intro e
  unfold exits at e
  have c := count_zero.mp e q F.qt
  simp only [if_neg n] at c
  omega

end Frame
end Avoidance
