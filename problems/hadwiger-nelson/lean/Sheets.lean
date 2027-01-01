import Darts

/-! Carry a second, ordinary triangulation along the same path.
The resulting orbit projects with constant fibre size to each factor. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open scoped Classical

variable {A B : Type*}

/-- Equivariant maps to a connected finite action have constant fibre size. -/
lemma equal_fibres [Fintype A] [Fintype B] (u v : A → A) (r s : B → B)
    (p : A → B) (hu : Bijective u) (hv : Bijective v)
    (hr : Injective r) (hs : Injective s)
    (ru : ∀ z, p (u z) = r (p z)) (sv : ∀ z, p (v z) = s (p z))
    (b : B) (conn : Connected r s b) : Fintype.card B ∣ Fintype.card A := by
  let cnt := fun y : B => ∑ z : A, if p z = y then 1 else (0 : ℕ)
  have same (f : A → A) (g : B → B) (hf : Bijective f) (hg : Injective g)
      (law : ∀ z, p (f z) = g (p z)) (y : B) : cnt (g y) = cnt y := by
    dsimp [cnt]
    rw [←shiftSum hf (fun z => if p z = g y then 1 else (0 : ℕ))]
    simp only [law,hg.eq_iff]
  have fixed (y : B) : cnt y = cnt b := by
    induction conn y with
    | refl => rfl
    | tail _ e ih =>
      rcases e with rfl|rfl
      · exact (same u r hu hr ru _).trans ih
      · exact (same v s hv hs sv _).trans ih
  refine ⟨cnt b, ?_⟩
  have total : (∑ y, cnt y) = Fintype.card A := by
    dsimp [cnt]
    rw [sum_comm]
    simp
  simpa [fixed] using total.symm

/-- The size of an extension by simultaneous turns and reversals is a common
multiple of the two sizes. The second action has only ordinary vertices. -/
theorem common_multiple [Fintype A] [Fintype B] (r s : A → A) (u v : B → B)
    (hr : ∀ x, r^[10] x=x) (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x)
    (hn : ∀ x, r^[5] x=x ∨ r^[5] (s x)=s x)
    (hu : ∀ y, u^[5] y=y) (hv : Involutive v) (hw : ∀ y, (u ∘ v)^[3] y=y)
    (a : A) (b : B) (ca : Connected r s a) (cb : Connected u v b) :
    ∃ n : ℕ, 0<n ∧ n≤420 ∧ Fintype.card A ∣ n ∧ Fintype.card B ∣ n := by
  let R : A × B → A × B := fun z => (r z.1,u z.2)
  let S : A × B → A × B := fun z => (s z.1,v z.2)
  have rot (z) : R^[5] z = (r^[5] z.1, z.2) := Prod.ext rfl (hu _)
  have ten (z) : R^[10] z = z := by
    rw [show 10=5+5 by rfl,iterate_add_apply,rot,rot]
    exact Prod.ext (hr _) rfl
  have two : Involutive S := fun z => Prod.ext (hs _) (hv _)
  have tri (z) : (R ∘ S)^[3] z = z := Prod.ext (ht _) (hw _)
  have sep (z) : R^[5] z=z ∨ R^[5] (S z)=S z := by
    rw [rot,rot]
    exact (hn z.1).imp (fun e => Prod.ext e rfl) (fun e => Prod.ext e rfl)
  obtain ⟨V,lim,hV⟩ := orbit_bound R S ten two tri sep (a,b)
  let U : ↥V → ↥V := fun z => ⟨R z.val,(hV _).mpr (((hV _).mp z.property).tail (.inl rfl))⟩
  let W : ↥V → ↥V := fun z => ⟨S z.val,(hV _).mpr (((hV _).mp z.property).tail (.inr rfl))⟩
  have ub := periodic_bijective (f:=U) (by decide : 0<10)
    (fun z => Subtype.ext (ten z.val))
  have wb : Involutive W := fun z => Subtype.ext (two z.val)
  have ir := (periodic_bijective (by decide : 0<10) hr).injective
  have iu := (periodic_bijective (by decide : 0<5) hu).injective
  have low : V.Nonempty := ⟨(a,b),(hV _).mpr .refl⟩
  refine ⟨Fintype.card (↥V), by rw [Fintype.card_coe]; exact card_pos.mpr low,
    by rw [Fintype.card_coe]; exact lim, ?_, ?_⟩
  · exact equal_fibres U W r s (fun z => z.val.1) ub wb.bijective ir hs.injective
      (fun _ => rfl) (fun _ => rfl) a ca
  · exact equal_fibres U W u v (fun z => z.val.2) ub wb.bijective iu hv.injective
      (fun _ => rfl) (fun _ => rfl) b cb

abbrev I := Fin 60
def rotI (i : I) : I :=
  let l : List (List Nat) := [
    [1, 3, 5, 6, 8, 9, 11, 13, 14, 16, 18, 0, 19, 20, 22],
    [2, 15, 25, 26, 27, 29, 4, 21, 24, 32, 33, 35, 37, 7, 28],
    [31, 40, 41, 43, 10, 34, 12, 36, 39, 47, 48, 49, 17, 42, 45],
    [46, 52, 53, 54, 23, 51, 56, 57, 58, 30, 50, 59, 44, 38, 55]]
  ⟨((l.getD (i.val/15) []).getD (i.val%15) 0)%60, Nat.mod_lt _ (by decide)⟩
def revI (i : I) : I :=
  let l : List (List Nat) := [
    [2, 4, 0, 7, 1, 10, 12, 3, 15, 17, 5, 18, 6, 21, 23],
    [8, 24, 9, 11, 28, 30, 13, 31, 14, 16, 34, 36, 38, 19, 39],
    [20, 22, 42, 44, 25, 45, 26, 46, 27, 29, 49, 50, 32, 51, 33],
    [35, 37, 54, 55, 40, 41, 43, 58, 59, 47, 48, 57, 56, 52, 53]]
  ⟨((l.getD (i.val/15) []).getD (i.val%15) 0)%60, Nat.mod_lt _ (by decide)⟩
def parI (i : I) : I :=
  let l : List (List Nat) := [
    [0, 0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8],
    [8, 9, 9, 10, 12, 13, 13, 14, 14, 16, 17, 18, 19, 19, 20],
    [20, 22, 24, 25, 25, 26, 26, 27, 27, 29, 31, 32, 32, 33, 33],
    [35, 37, 39, 40, 40, 41, 43, 46, 47, 47, 48, 51, 52, 52, 53]]
  ⟨((l.getD (i.val/15) []).getD (i.val%15) 0)%60, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 2800000

theorem ico : ∀ i : I, rotI^[5] i=i ∧ revI (revI i)=i ∧ (rotI ∘ revI)^[3] i=i ∧
    (i=0 ∨ ((parI i).val < i.val ∧ (i=rotI (parI i) ∨ i=revI (parI i)))) := by
  decide +kernel

theorem ico_paths (i : I) :
    Relation.ReflTransGen (fun a b => b=rotI a ∨ b=revI a) 0 i := by
  rcases (ico i).2.2.2 with eq|⟨lt,h⟩
  · rw [eq]
  · exact (ico_paths (parI i)).tail h
termination_by i.val

/-- The base turns have period five, and the two ends of each
directed edge are in different turn cycles. -/
theorem ico_local : ∀ i : I, rotI i≠i ∧ rotI (rotI i)≠i ∧ revI i≠i ∧
    rotI (revI i)≠i ∧ ∀ j : Fin 5, rotI^[j.val] i ≠ revI i := by
  decide +kernel

/-- Every transitive size divides one of 60, 120, ..., 420. -/
theorem divides_sheet_count [Fintype A] (r s : A → A)
    (hr : ∀ x, r^[10] x=x) (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x)
    (hn : ∀ x, r^[5] x=x ∨ r^[5] (s x)=s x)
    (a : A) (ca : Connected r s a) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ Fintype.card A ∣ 60*k := by
  obtain ⟨m,pos,bnd,d,e⟩ := common_multiple r s rotI revI hr hs ht hn
    (fun i => (ico i).1) (fun i => (ico i).2.1) (fun i => (ico i).2.2.1)
    a 0 ca ico_paths
  rw [Fintype.card_fin] at e
  obtain ⟨k,rfl⟩ := e
  exact ⟨k, by omega, by omega, d⟩

theorem size_gap [Fintype A] (r s : A → A)
    (hr : ∀ x, r^[10] x=x) (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x)
    (hn : ∀ x, r^[5] x=x ∨ r^[5] (s x)=s x)
    (a : A) (ca : Connected r s a) :
    Fintype.card A ≤ 210 ∨ Fintype.card A = 240 ∨ Fintype.card A = 300 ∨
    Fintype.card A = 360 ∨ Fintype.card A = 420 := by
  obtain ⟨k,b,c,d,h⟩ := divides_sheet_count r s hr hs ht hn a ca
  rcases d with _|_|d
  · simp at h; omega
  · simp at h; omega
  · have h2 : Fintype.card A * 2 ≤ 60*k := by
      rw [h]
      exact Nat.mul_le_mul_left _ (by omega)
    left
    omega

end PlaneSix.Darts
