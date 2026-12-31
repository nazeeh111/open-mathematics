import Contraction
import StateAvoidance

namespace Avoidance

variable {S A : Type} {δ : S → A → S} {a : A} {P D : List S}

def powers (a : A) (m : Nat) := (List.range m).map fun i => List.replicate i a

/-- C lists a simple cycle of the letter a, starting the traversal from
    any of its members. The last field specifies one full turn. -/
structure Circle (δ : S → A → S) (a : A) (C : List S) : Prop where
  clean : C.Nodup
  nonempty : 0 < C.length
  closed : ∀ x ∈ C, δ x a ∈ C
  round : ∀ x ∈ C, ((powers a C.length).map (run δ x)).Perm C
  period : ∀ x ∈ C, run δ x (List.replicate C.length a) = x

theorem short_power {g : List A} {m : Nat} (hg : g ∈ powers a m) :
    ∃ i < m, g = List.replicate i a := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  exact ⟨i,List.mem_range.mp hi,rfl⟩

theorem Circle.stable (H : Circle δ a P) (k : Nat) (x : S) (hx : x ∈ P) :
    run δ x (List.replicate k a) ∈ P := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih _ (H.closed x hx)

private theorem rep_add (i j : Nat) (z : A) :
    List.replicate (i+j) z = List.replicate i z ++ List.replicate j z := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem Circle.unique (H : Circle δ a P) {q : S} (hq : q ∈ P) (y : S) (hy : y ∈ P) :
    ∃ i < P.length, ∀ x ∈ P, (run δ x (List.replicate i a) = q ↔ x = y) := by
  obtain ⟨g,hg,e⟩ := List.mem_map.mp ((H.round _ hy).mem_iff.mpr hq)
  obtain ⟨i,hi,rfl⟩ := short_power hg
  refine ⟨i,hi,fun x hx => ⟨fun eq => ?_,fun xy => xy.symm ▸ e⟩⟩
  have undo (z : S) (hz : z ∈ P) :
      run δ (run δ z (List.replicate i a)) (List.replicate (P.length-i) a) = z := by
    rw [← run_app,← rep_add, Nat.add_sub_of_le (by omega),H.period z hz]
  calc
    x = run δ (run δ x (List.replicate i a)) (List.replicate (P.length-i) a) :=
      (undo _ hx).symm
    _ = y := by rw [eq,← e]; exact undo _ hy

theorem toFrame (H : Circle δ a P) (K : Circle δ a D) (q : S) (hq : q ∈ P)
    (Q : List S) (cover : ∀ x, x ∈ Q)
    (lp : P.length ≤ Q.length) (ld : D.length ≤ Q.length)
    (dis : ∀ x ∈ D, x ∉ P)
    (proj : ∀ x, run δ x (List.replicate Q.length a) ∈ P ∨
      run δ x (List.replicate Q.length a) ∈ D) :
    Frame δ Q P D (List.replicate Q.length a) q (powers a D.length) := by
  refine ⟨cover,hq,H.clean,dis,proj,?_,by simp,ld,?_,?_,?_,K.round⟩
  · have ne := K.nonempty
    have ex : ∃ x, x ∈ D := by
      cases D with
      | nil => simp at ne
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨x,hx⟩ := ex
    exact ⟨x,K.stable _ x hx⟩
  · intro y hy
    obtain ⟨i,hi,e⟩ := H.unique hq y hy
    refine ⟨List.replicate i a, by rw [List.length_replicate]; omega, ?_⟩
    intro x hx
    rcases hx with hx|hx
    · exact e x hx
    · exact ⟨fun eq => False.elim (dis _ (K.stable i x hx) (eq.symm ▸ hq)),
        fun eq => False.elim (dis _ hx (eq.symm ▸ hy))⟩
  · intro g hg
    obtain ⟨i,hi,rfl⟩ := short_power hg
    rw [List.length_replicate]; omega
  · intro g hg x hx
    obtain ⟨i,_,rfl⟩ := short_power hg
    exact H.stable i _ hx

/-- Binary transition rows in the types of the original problem.
    The hypothesis permits tails of any lengths leading to the two cycles. -/
theorem two_cycles {n : Nat} (step : Fin n → Fin 2 → Fin n)
    (connected : StateAvoidance.StronglyConnected step)
    (sync : StateAvoidance.Synchronizing step)
    (c : Fin 2) (C E : List (Fin n))
    (hc : Circle step c C) (he : Circle step c E)
    (sep : ∀ x ∈ E, x ∉ C)
    (proj : ∀ x, run step x (List.replicate n c) ∈ C ∨
      run step x (List.replicate n c) ∈ E)
    (s : Nat) (root : n ≤ s*s) (q : Fin n) :
    ∃ w : List (Fin 2), w.length ≤ (7+18*s)*n ∧ StateAvoidance.Avoids step q w := by
  let Q := List.finRange n
  have len : Q.length = n := List.length_finRange
  have cover : ∀ x : Fin n, x ∈ Q := by
    intro x
    apply List.mem_iff_getElem.mpr
    exact ⟨x.val,by rw [len]; exact x.isLt, by simp [Q]⟩
  have cl := StateAvoidance.nodupLengthLe C Q hc.clean (fun {_} _ => cover _)
  have el := StateAvoidance.nodupLengthLe E Q he.clean (fun {_} _ => cover _)
  have r : Q.length ≤ s*s := len.symm ▸ root
  by_cases t : q ∈ C
  · have F := toFrame hc he q t Q cover cl el sep (by rw [len]; exact proj)
    obtain ⟨v,hv,vq⟩ := F.upper connected sync s (Nat.le_trans el r)
    rw [len] at hv
    exact ⟨v,hv,vq⟩
  by_cases u : q ∈ E
  · have F := toFrame he hc q u Q cover el cl
      (fun x xC xE => sep x xE xC) (by rw [len]; exact fun x => (proj x).symm)
    obtain ⟨v,hv,vq⟩ := F.upper connected sync s (Nat.le_trans cl r)
    rw [len] at hv
    exact ⟨v,hv,vq⟩
  refine ⟨List.replicate n c,?_,?_⟩
  · rw [List.length_replicate,Nat.add_mul]; omega
  · intro x hx
    change run step x (List.replicate n c) = q at hx
    have mem := proj x
    rw [hx] at mem
    exact mem.elim t u

end Avoidance
