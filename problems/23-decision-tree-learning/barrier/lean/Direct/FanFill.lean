import Direct.FanMarch

/-! Independent choices in disjoint input blocks and signed raw bits. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

theorem fuse (ts : List (DT I)) (part : splitUp ts)
    {ys : List ℂ} (ok : List.Forall₂ hits ts ys) :
    ∃ x, (∀ i, safe (x i)) ∧ ts.map (interp x) = ys := by
  induction ok with
  | nil => exact ⟨fun _ => 0,fun _ => safe_zero,rfl⟩
  | @cons t a ts ys head _ ih =>
    obtain ⟨p,r⟩ := List.pairwise_cons.mp part
    obtain ⟨x,s,v⟩ := head
    obtain ⟨y,w,u⟩ := ih r
    let z := fun i => if i ∈ area t then x i else y i
    have ea : interp z t = a := (locality t z x
      (fun i hi => if_pos hi)).trans v
    have rest : ts.map (interp z) = ys := by
      calc
        ts.map (interp z) = ts.map (interp y) := by
          apply List.map_congr_left
          intro b hb
          exact locality b z y (fun _ hi => if_neg
            (fun h => Finset.disjoint_left.mp (p b hb) h hi))
        _ = ys := u
    exact ⟨z,fun i => by dsimp [z];split;exact s i;exact w i,
      by rw [List.map_cons,ea,rest]⟩

theorem sweep_image (k : ℕ) {ts : List (DT I)} (part : splitUp ts)
    {ys : List ℂ} (ok : List.Forall₂ hits ts ys) :
    hits (sweep k ts) (pass k ys) := by
  obtain ⟨x,hx,same⟩ := fuse ts part ok
  exact ⟨x,hx,by rw [sweep_poly,same]⟩

/-- A signed raw literal. The bit high i is charged and gives the
literal output b. -/
def raw (high : Input I) (b : Bool) (i : I) : DT I :=
  .ask i (.leaf (if high i then !b else b)) (.leaf (if high i then b else !b))

omit [DecidableEq I] in
theorem raw_hits (high : Input I) (b : Bool) (i : I)
    {z : ℂ} (h : safe z) : hits (raw high b i) z := by
  by_cases e : high i = b
  · refine ⟨fun _ => z,fun _ => h,?_⟩
    cases b <;> simp [raw,interp,digit,e]
  refine ⟨fun _ => 1-z,fun _ => safe_flip h,?_⟩
  cases b <;> cases p : high i <;> simp_all [raw,interp,digit]

omit [DecidableEq I] in
theorem raw_count (high x : Input I) (b : Bool) (i : I) :
    count high x (raw high b i) = fee b ((raw high b i).run x) := by
  cases e : high i <;> cases g : x i <;> cases b <;>
    simp [fee,count,raw,e,g,UniformBarrier.Tree.run]

theorem raw_split (high : Input I) (b : Bool) {l : List I} (h : l.Nodup) :
    splitUp (l.map (raw high b)) := by
  rw [splitUp,List.pairwise_map]
  exact h.imp fun {i j} ne => by
    simp [area,raw,Ne.symm ne]

theorem raw_sweep (high : Input I) (b : Bool) (k : ℕ) {l : List I} (h : l.Nodup) :
    fresh (sweep k (l.map (raw high b))) := by
  apply sweep_fresh _ _ (raw_split _ _ h)
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simp [raw,fresh,avoids]

end Direct.Fan
