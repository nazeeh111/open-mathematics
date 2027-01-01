import Frame
import StateAvoidance

/- Cuts are represented by the corresponding prefixes, in reverse order.
   The state action is the usual left fold. No choice of input distribution
   or mixing assumption is used. -/
namespace Avoidance.Returns

variable {S A : Type} (δ : S → A → S) (q : S)

def apart (v u : List A) : Prop := ∃ z, v = u ++ z ∧ run δ q z ≠ q

structure Cuts (v : List A) (E : List (List A)) : Prop where
  pos : ∀ u ∈ E, u <+: v
  separate : E.Pairwise (apart δ q)

def Cover (B : List S) (v : List A) : Prop :=
  ∀ u, u <+: v → ∃ x ∈ B, run δ x u = q

variable [DecidableEq S] {v : List A} {E : List (List A)}

private theorem one (h : E.Pairwise (apart δ q)) (x : S) :
    count E (fun u => test (run δ x u) q) ≤ 1 := by
  induction E with
  | nil => simp [count_nil]
  | cons v E ih =>
    obtain ⟨j,f⟩ := List.pairwise_cons.mp h
    rw [count_cons]
    by_cases eq : run δ x v = q
    · have z : count E (fun u => test (run δ x u) q) = 0 := by
        apply count_zero.mpr
        intro u hu
        obtain ⟨s,vs,no⟩ := j u hu
        apply if_neg
        intro same
        rw [vs,run_app,same] at eq
        exact no eq
      rw [z]; simp [test,eq]
    · simpa [test,eq] using ih f

theorem volume (cuts : Cuts δ q v E) (B : List S) :
    count E (fun u => pre δ B q u) ≤ B.length := by
  unfold pre
  rw [count_swap E B (fun u x => test (run δ x u) q)]
  have a := count_le (D:=B) (fun x _ => one δ q cuts.separate x)
  rwa [count_const,Nat.mul_one] at a

theorem capacity (cuts : Cuts δ q v E) {B : List S} (c : Cover δ q B v) :
    E.length ≤ B.length := by
  have ge : count E (fun _ => 1) ≤ count E (fun u => pre δ B q u) := by
    apply count_le
    intro u hu
    obtain ⟨x,hx,eq⟩ := c u (cuts.pos _ hu)
    have ne : pre δ B q u ≠ 0 := fun z => (pre_zero ..).mp z x hx eq
    omega
  rw [count_const,Nat.mul_one] at ge
  exact Nat.le_trans ge (volume δ q cuts B)

theorem certificate (cuts : Cuts δ q v E) (p : List A) (R : List S)
    (image : ∀ x, run δ x p ∈ R) (shortage : R.length < E.length) :
    ∃ u, u <+: v ∧ StateAvoidance.Avoids δ q (p++u) := by
  apply Classical.byContradiction
  intro no
  apply (Nat.not_le_of_lt shortage)
  apply capacity δ q cuts
  intro u hu
  apply Classical.byContradiction
  intro none
  apply no
  refine ⟨u,hu,?_⟩
  intro x e
  change run δ x (p++u) = q at e
  rw [run_app] at e
  exact none ⟨_,image x,e⟩

/- Each live history has one point in B. It need not have been
   supplied by the initial state set. -/
structure Trace (v : List A) (E : List (List A)) (B : List S) : Prop extends
    Cuts δ q v E where
  nodup : B.Nodup
  live : ∀ u ∈ E, ∃ z, v=u++z ∧ run δ q z ∈ B

variable (Q : List S) (all : ∀ x, x ∈ Q) (nd : Q.Nodup)
    (avoid : ∃ w, StateAvoidance.Avoids δ q w)

include all avoid in
private theorem change_count (B : List S) :
    ∃ u : List A, u.length ≤ Q.length ∧ pre δ B q u ≠ 1 := by
  obtain ⟨v,hv⟩ := avoid
  have aux : ∀ u : List A, total B (fun x => (test (u.foldl δ x) q : Int)) =
      (pre δ B q u : Int) := fun u => by simpa [run] using obs δ B q u []
  have ex : ∃ u : List A, total B (fun x => (test (u.foldl δ x) q : Int)) ≠ 1 := by
    refine ⟨v,?_⟩
    rw [aux,(pre_zero ..).mpr (fun x _ => hv x)]
    decide
  obtain ⟨u,l,h,_⟩ := discrepancy δ Q B all 1 (fun y => (test y q : Int)) ex
  rw [aux] at h
  exact ⟨u,l,by omega⟩

private theorem distinct_bound (u : List A) (B R : List S)
    (clean : R.Nodup) (yes : ∀ y ∈ R, ∃ x ∈ B, run δ x u = y) :
    R.length + pre δ B q u ≤ B.length + 1 := by
  by_cases hq : q ∈ R
  · have le : count R (fun y => 1 + (pre δ B q u - 1) * test q y)
        ≤ count R (fun y => pre δ B y u) := by
      apply count_le
      intro y hy
      have pos : 1 ≤ pre δ B y u := by
        obtain ⟨x,m,e⟩ := yes _ hy
        exact Nat.pos_of_ne_zero fun z => (pre_zero ..).mp z x m e
      by_cases h : q = y
      · subst y
        simp [test]
        omega
      · simpa [test,h] using pos
    rw [count_add,count_const,Nat.mul_one,count_mul,count_test R clean q,if_pos hq,
        Nat.mul_one,entry_sum δ B u clean] at le
    have := balance δ B R u
    omega
  · have cl := List.nodup_cons.mpr ⟨hq,clean⟩
    have le : count R (fun _ => 1) ≤ count R (fun y => pre δ B y u) := by
      apply count_le
      intro y hy
      obtain ⟨x,m,e⟩ := yes _ hy
      exact Nat.pos_of_ne_zero fun z => (pre_zero ..).mp z x m e
    rw [count_const,Nat.mul_one] at le
    have f := entry_sum δ B u cl
    rw [count_cons] at f
    have := balance δ B (q::R) u
    omega

include all nd avoid in
private theorem advance {B : List S} (H : Trace δ q v E B) :
    ∃ u F R, u.length ≤ Q.length ∧ Trace δ q (v++u) F R ∧
      q ∈ R ∧ 2*E.length + R.length + 1 ≤ 2*F.length + B.length := by
  classical
  obtain ⟨u,lu,du⟩ := change_count δ q Q all avoid B
  let Y := Q.filter fun y => decide (∃ x ∈ B, run δ x u = y)
  have mem (y : S) : y ∈ Y ↔ ∃ x ∈ B, run δ x u = y := by simp [Y,all]
  have ny : Y.Nodup := nd.sublist List.filter_sublist
  have tr : Trace δ q (v++u) E Y := by
    refine ⟨⟨fun z hz => (H.pos z hz).trans (List.prefix_append _ _),H.separate⟩,ny,?_⟩
    intro z hz
    obtain ⟨t,vt,m⟩ := H.live _ hz
    exact ⟨t++u,by rw [vt,List.append_assoc],(mem _).mpr ⟨_,m,(run_app ..).symm⟩⟩
  have le := distinct_bound δ q u B Y ny (fun y hy => (mem y).mp hy)
  by_cases h : q ∈ Y
  · have pos : 0 < pre δ B q u := by
      obtain ⟨x,m,e⟩ := (mem q).mp h
      exact Nat.pos_of_ne_zero fun z => (pre_zero ..).mp z x m e
    exact ⟨u,E,Y,lu,tr,h,by omega⟩
  · have len : Y.length ≤ B.length := by
      have sub : Y ⊆ B.map (fun x => run δ x u) := by
        intro y hy
        exact List.mem_map.mpr ((mem _).mp hy)
      have b := StateAvoidance.nodupLengthLe _ _ ny sub
      rwa [List.length_map] at b
    refine ⟨u,(v++u)::E,q::Y,lu,⟨⟨?_,?_⟩,List.nodup_cons.mpr ⟨h,ny⟩,?_⟩,by simp,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact List.prefix_refl _
      · exact tr.pos _ m
    · apply List.pairwise_cons.mpr
      refine ⟨?_,tr.separate⟩
      intro z hz
      obtain ⟨s,eq,k⟩ := tr.live z hz
      exact ⟨s,eq,fun e => h (e ▸ k)⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ⟨[],by simp,by simp [run]⟩
      obtain ⟨s,eq,k⟩ := tr.live z m
      exact ⟨s,eq,List.mem_cons_of_mem _ k⟩
    · simp only [List.length_cons]; omega

include all nd avoid in
theorem many (r : Nat) :
    ∃ v E, v.length ≤ (2*r-1)*Q.length ∧ r < E.length ∧ Cuts δ q v E := by
  have step (j : Nat) : ∃ v E B, v.length ≤ j*Q.length ∧
      Trace δ q v E B ∧ q ∈ B ∧ B.length+j+1 ≤ 2*E.length := by
    induction j with
    | zero =>
      refine ⟨[],[[]],[q],by simp,⟨⟨?_,by simp⟩,by simp,?_⟩,by simp,by simp⟩
      · intro z hz
        simp only [List.mem_singleton] at hz
        subst z
        exact List.prefix_refl _
      · intro z hz
        simp only [List.mem_singleton] at hz
        subst z
        exact ⟨[],rfl,by simp [run]⟩
    | succ j ih =>
      obtain ⟨v,E,B,l,t,c,e⟩ := ih
      obtain ⟨u,F,R,lu,h,hc,hz⟩ := advance δ q Q all nd avoid t
      refine ⟨_,_,_,?_,h,hc,?_⟩
      · rw [List.length_append,Nat.succ_mul]; omega
      · omega
  obtain ⟨v,E,B,l,t,c,e⟩ := step (2*r-1)
  have := List.length_pos_of_mem c
  exact ⟨v,E,l,by omega,t.toCuts⟩

end Avoidance.Returns

#print axioms Avoidance.Returns.volume
#print axioms Avoidance.Returns.certificate
#print axioms Avoidance.Returns.many
