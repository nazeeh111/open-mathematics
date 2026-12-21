import Direct.FanFloor

/-! A witnessing pair exists using only the finite set of test values. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

def alphabet : Set ℂ := {0,1,tip,1-tip,tip^2,(1-tip)^2}

theorem compass {x : ℂ} (h : inZ x) : x ∈ alphabet := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [alphabet]

theorem fixed_finite (s : ℕ) :
    {xs : List ℂ | xs.length = s ∧ ∀ x ∈ xs, x ∈ alphabet}.Finite := by
  induction s with
  | zero =>
    apply (Set.finite_singleton ([] : List ℂ)).subset
    intro l h
    exact List.length_eq_zero_iff.mp h.1
  | succ s ih =>
    have a : alphabet.Finite := by
      unfold alphabet
      exact (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _
    apply (Set.Finite.image2 List.cons a ih).subset
    rintro (_|⟨x,xs⟩) h
    · exact False.elim (Nat.succ_ne_zero _ h.1.symm)
    exact ⟨x,h.2 x List.mem_cons_self,xs,
      ⟨Nat.succ.inj h.1,fun z hz => h.2 z (List.mem_cons_of_mem _ hz)⟩,rfl⟩

theorem board_finite (s a : ℕ) : {xs | board s a xs}.Finite := by
  apply (fixed_finite s).subset
  rintro l (⟨len,f,r,rfl,_,front,last⟩|⟨t,x,rfl,_,either,rfl⟩)
  · refine ⟨len,fun z hz => ?_⟩
    rcases List.mem_append.mp hz with hf|hr
    · exact compass (front z hf)
    rw [last z hr]
    simp [alphabet]
  refine ⟨by simp,fun z hz => ?_⟩
  rcases List.mem_append.mp hz with hf|hr
  · rw [(List.mem_replicate.mp hf).2]
    simp [alphabet]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases either with rfl|rfl <;> rcases hr with rfl|rfl <;> simp [alphabet]

theorem corner_finite (ps : List Pole) : {xs | corner ps xs}.Finite := by
  induction ps with
  | nil =>
    refine (Set.finite_singleton ([] : List ℂ)).subset ?_
    intro l h
    cases h
    rfl
  | cons p ps ih =>
    apply ((ih.image (List.cons p.1)).union (ih.image (List.cons p.2))).subset
    intro l h
    cases h with
    | lo e => exact .inl ⟨_,e,rfl⟩
    | hi e => exact .inr ⟨_,e,rfl⟩

theorem corner_first (ps : List Pole) : corner ps (ps.map Prod.fst) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .lo ih

def reflectOut (b : Bool) (x : ℂ) := if b then (1:ℂ)-x else x

theorem reflect_diff (b : Bool) (x y : ℂ) :
    ‖reflectOut b x - reflectOut b y‖ = ‖x-y‖ := by
  cases b
  · rfl
  change ‖1-x-(1-y)‖ = _
  rw [show (1:ℂ)-x-(1-y) = y-x by ring,norm_sub_rev]

def imageAt (ps : List Pole) (s a q : ℕ) (b : Bool) : Set ℂ :=
  Set.image2 (fun xs ys => reflectOut b (pass (q+1) (xs++ys)))
    {xs | corner ps xs} {ys | board s a ys}

theorem image_pair (ps : List Pole) (s a q : ℕ) (b : Bool) :
    ∃ p : Pole, p.1 ∈ imageAt ps s a q b ∧ p.2 ∈ imageAt ps s a q b ∧
      ∀ x ∈ imageAt ps s a q b, ∀ y ∈ imageAt ps s a q b, ‖x-y‖ ≤ ‖p.1-p.2‖ := by
  let D := imageAt ps s a q b
  have h : D.Finite := Set.Finite.image2 _ (corner_finite ps) (board_finite s a)
  have e : D.Nonempty := ⟨_,_,corner_first ps,_,.inl (ones_cube s a),rfl⟩
  obtain ⟨p,mem,top⟩ := (h.prod h).exists_maximal_wrt
    (fun t : Pole => ‖t.1-t.2‖) _ (e.prod e)
  refine ⟨p,mem.1,mem.2,fun x hx y hy => ?_⟩
  exact le_of_not_gt fun z => z.ne (top (x,y) ⟨hx,hy⟩ z.le)

end Direct.Fan
