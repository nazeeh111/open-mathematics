import StackSpacing

/-! When a gap has no lower layer, the requested difference at
the next split may be arbitrary. Reserve a clear interval for it. -/
namespace Morgan.Stack
open Sweep

variable {s : Int} {P : Pages} {a : Wall} {l r : Nat}

theorem step_down (s : Int) (ne : s ≠ 0) : (s-stepSign s).natAbs + 1 = s.natAbs := by
  unfold stepSign
  split <;> omega

theorem reserve_in (upper : a.lo < l) (lower : r < a.hi)
    (openAt : Room P a.page l a.lo)
    (clear : ∀ q x y, l ≤ x → x ≤ r → l ≤ y → y ≤ r → Room P q x y)
    (s : Int) : ∃ p, ∀ x y z, l+s.natAbs ≤ x → x ≤ z → z ≤ y → y+s.natAbs ≤ r →
        Walk P a p x y z s := by
  by_cases zero : s = 0
  · subst s
    refine ⟨a.page,?_⟩
    intro x y z xl xz zy yr
    exact .endAt (by omega) (by omega) rfl
      (Room.trans (clear _ z l (by omega) (by omega) (by omega) (by omega)) openAt)
  have k := step_down s zero
  obtain ⟨p,h⟩ := reserve_in upper lower openAt clear (s - stepSign s)
  refine ⟨!p,?_⟩
  intro x y z xl xz zy yr
  by_cases q : right (-stepSign s) (!p) = true
  · apply Walk.via (t := y+1) zero (by simp [Side,q])
    · exact clear _ _ _ (by omega) (by omega) (by omega) (by omega)
    rw [Bool.not_not]
    exact h _ _ _ (by omega) (by omega) (by omega) (by omega)
  · apply Walk.via (t := x-1) zero (by simp [Side,q]; omega)
    · exact clear _ _ _ (by omega) (by omega) (by omega) (by omega)
    rw [Bool.not_not]
    exact h _ _ _ (by omega) (by omega) (by omega) (by omega)
termination_by s.natAbs
decreasing_by have := step_down s zero; omega

structure Bay (X : List Event) (w : Ranks) (P : Pages) (i j : Nat) (s : Int) (b : Wall) : Prop where
  regular : b.ok
  light : b.clear P
  clear : ∀ k, born X k → w k = b ∨ Distinct (w k) b
  below : j ≠ 0 → w j = b
  entry : i ≠ 0 → Door P (w i) b s

theorem findBay {X : List Event} {C : List Gap} {i j : Nat}
    (h : Sound X C) (m : gap i j s ∈ C) :
    ∃ w P b, Done X w P ∧ View (born X) w P C ∧ Bay X w P i j s b := by
  obtain ⟨w,P,d,v⟩ := h
  have q := v _ m
  by_cases nz : j = 0
  case neg =>
    obtain ⟨bj,cj⟩ : born X j ∧ (w j).clear P := q.below nz
    refine ⟨w,P,w j,d,v,⟨d.clean.ok bj,cj,?_,fun _ => rfl,fun z => q.link z nz⟩⟩
    intro k bk
    by_cases kj : k = j
    · exact .inl (kj ▸ rfl)
    exact .inr (d.clean.distinct bk bj kj)
  subst j
  obtain ⟨f,hf⟩ := space (2*s.natAbs+4)
  have remap := Remap d v hf.strict
  by_cases iz : i = 0
  · let b : Wall := ⟨0,1,true⟩
    refine ⟨_,_,b,remap.1,remap.2,⟨Nat.lt_succ_self 0,?_,?_,by simp,fun e => False.elim (e iz)⟩⟩
    · rintro _ _ ⟨x,y,_,rfl,rfl⟩
      have := hf.start x; have := hf.start y
      simp only [b,Free,Arches.Apart,Arches.inside]
      omega
    intro k _
    apply Or.inr
    apply Or.inr
    apply Or.inl
    change 1 < f _
    have := hf.start (w k).lo
    omega
  obtain ⟨bi,ci⟩ : born X i ∧ (w i).clear P := q.above iz
  have ok : (w i).lo < (w i).hi := d.clean.ok bi
  let x := (w i).lo
  let l := f x + 1
  let u := f x + (2*s.natAbs+3)
  have low : ((w i).map f).lo < l := Nat.lt_succ_self _
  have high : u < ((w i).map f).hi := by
    have t := hf.span ok
    unfold u x; dsimp [Wall.map]; omega
  have near (z) (a : l ≤ z) (b : z ≤ u) : Near f x z := by
    unfold l at a; unfold u at b
    exact hf.near (by omega) (by omega)
  have openAt : Room (lift f P) (w i).page l (f x) :=
    Room.near (Room.left ci) (near _ (Nat.le_refl _) (by unfold l u; omega))
      (Strict.near hf.strict x)
  have clear (q x' y') (a : l ≤ x') (b : x' ≤ u) (c : l ≤ y') (e : y' ≤ u) :
      Room (lift f P) q x' y' :=
    Room.window (near x' a b) (near y' c e) (.inl (by unfold l at a c; omega))
  obtain ⟨p,hp⟩ := reserve_in low high openAt clear s
  let z := l + s.natAbs
  let b : Wall := ⟨z,z+1,p⟩
  have zl : l ≤ z := by unfold z; omega
  have zu : z+1+s.natAbs ≤ u := by unfold z l u; omega
  refine ⟨_,_,b,remap.1,remap.2,
    ⟨Nat.lt_succ_self _,clear p z (z+1) zl (by omega) (by omega) (by omega),
      ?_,by simp,fun _ => hp z (z+1) z (Nat.le_refl _) (Nat.le_refl _) (by omega) zu⟩⟩
  intro k bk
  exact .inr (beside (d.clean.ok bk) hf.strict (Nat.lt_succ_self _)
    (near z zl (by omega)) (near (z+1) (by omega) (by omega)) (.inl (by unfold l at zl; omega)))

end Morgan.Stack
