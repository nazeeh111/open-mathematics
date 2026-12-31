import Frame

namespace Avoidance

private theorem least {B : Nat → Prop} (exists_b : ∃ b, B b) :
    ∃ b, B b ∧ ∀ t, B t → b ≤ t := by
  classical
  obtain ⟨b,hb⟩ := exists_b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ t, B t ∧ t < b
    · obtain ⟨t,ht,e⟩ := h
      exact ih t e ht
    exact ⟨b,hb,fun t ht => Nat.le_of_not_gt fun l => h ⟨t,ht,l⟩⟩

variable {S A : Type} [DecidableEq S]
variable {δ : S → A → S} {Q P D : List S} {p : List A} {q : S} {G : List (List A)}

def seed (δ : S → A → S) (Q P D : List S) (p : List A) (b : Nat) :=
  ∃ (u : List A) (y : S), u.length ≤ Q.length ∧ y ∈ P ∧
    pre δ P y (u ++ p) = 0 ∧ pre δ D y (u ++ p) = b

namespace Frame

variable (F : Frame δ Q P D p q G)
include F

theorem minimum (reach : ∀ x y, ∃ w, run δ x w = y) :
    ∃ b, seed δ Q P D p b ∧ ∀ t, seed δ Q P D p t → b ≤ t := by
  apply least
  obtain ⟨u,lu,h⟩ := F.escaping reach
  have e : ∃ y ∈ P, pre δ P y (u ++ p) = 0 := by
    apply Classical.byContradiction
    intro h'
    have c : count P (fun _ => 1) ≤ count P (fun y => pre δ P y (u ++ p)) := by
      apply count_le
      intro y hy
      exact Nat.pos_of_ne_zero fun hn => h' ⟨y,hy,hn⟩
    rw [entry_sum _ _ _ F.clean, count_const, Nat.mul_one] at c
    have := balance δ P P (u ++ p)
    omega
  obtain ⟨y,hp,he⟩ := e
  exact ⟨_,u,y,lu,hp,he,rfl⟩

theorem from_seed {b : Nat} (hb : seed δ Q P D p b) :
    ∃ v : List A, v.length ≤ 3*Q.length ∧ pre δ P q v = 0 ∧ pre δ D q v = b := by
  obtain ⟨u,y,lu,hy,c,d⟩ := hb
  obtain ⟨z,lz,hz⟩ := F.isolate y hy
  have e : ∀ B : List S, pre δ B q ((u++p)++z) = pre δ B y (u++p) := by
    intro B
    apply count_congr
    intro x _
    rw [run_app]
    have h : run δ x (u ++ p) ∈ P ∨ run δ x (u ++ p) ∈ D := by
      rw [run_app]; exact F.project _
    unfold test
    simp only [hz _ h]
  have := F.plen
  exact ⟨_,by simp only [List.length_append]; omega,(e P).trans c,(e D).trans d⟩

theorem flux {b : Nat} (minb : ∀ t, seed δ Q P D p t → b ≤ t)
    (u : List A) (lu : u.length ≤ Q.length) :
    b * exits δ P P (u++p) ≤ entry δ D P (u++p) ∧
    (pre δ (weighted D P b) q (u++p) ≠ b →
      b * exits δ P P (u++p) < entry δ D P (u++p)) := by
  let v := u ++ p
  let f := fun y => pre δ (weighted D P b) y v
  have fc (y : S) : f y = pre δ D y v + b * pre δ P y v :=
    count_weighted D P b (fun x => test (run δ x v) y)
  have h : ∀ y ∈ P, b ≤ f y := by
    intro y hy
    rw [fc]
    by_cases e : pre δ P y v = 0
    · have c := minb (pre δ D y v) ⟨u,y,lu,hy,e,rfl⟩
      rw [e,Nat.mul_zero,Nat.add_zero]
      exact c
    · have t := Nat.mul_le_mul_left b (show 1 ≤ pre δ P y v by omega)
      rw [Nat.mul_one] at t
      omega
  have s : count P f = entry δ D P v + b * entry δ P P v := by
    rw [entry_sum _ _ _ F.clean]
    exact count_weighted D P b (fun x => if run δ x v ∈ P then 1 else 0)
  have k : count P (fun _ => b) = b * entry δ P P v + b * exits δ P P v := by
    rw [count_const, ← Nat.mul_add, balance, Nat.mul_comm]
  have tot : count P (fun _ => b) ≤ count P f := count_le h
  change b * exits δ P P v ≤ entry δ D P v ∧
    (f q ≠ b → b * exits δ P P v < entry δ D P v)
  refine ⟨by omega, fun ne => ?_⟩
  have strict : count P (fun _ => b) ≠ count P f :=
    fun e => ne (count_tight (f:=fun _ => b) (g:=f) h e q F.qt).symm
  omega

theorem gates {b : Nat} (minb : ∀ t, seed δ Q P D p t → b ≤ t)
    (pos : 0 < b) (reach : ∀ x y, ∃ w, run δ x w = y)
    (sync : ∃ w y, ∀ x, run δ x w = y) :
    (∃ u : List A, u.length ≤ Q.length ∧
      b * exits δ P P (u++p) < entry δ D P (u++p)) ∧
    (∃ u : List A, u.length ≤ Q.length ∧ 0 < exits δ P P (u++p) ∧
      b * exits δ P P (u++p) ≤ entry δ D P (u++p)) := by
  obtain ⟨u,l,d⟩ := F.short_difference (weighted D P b) b pos reach sync
  obtain ⟨w,l',e⟩ := F.escaping reach
  exact ⟨⟨u,l,(F.flux minb u l).2 d⟩,⟨w,l',e,(F.flux minb w l').1⟩⟩

end Frame
end Avoidance
