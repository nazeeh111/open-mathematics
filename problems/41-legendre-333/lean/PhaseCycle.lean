import PhaseMove

/-! Rigidity of the seven possible letters even after reducing at 13. -/
namespace Legendre.Trip.Phase
open Finset Eis
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

def letter (k : Fin 7) : I :=
  if k.val=0 then 0 else if k.val=1 then 1 else if k.val=2 then rho
  else if k.val=3 then rho^2 else if k.val=4 then -1
  else if k.val=5 then -rho else -(rho^2)

def Small (x : R) := ∀ i, ∃ k, x i=letter k

theorem part_small {a : SignWord} (h : signs a) (i : N) :
    Small (part a i) := by
  intro j
  simp only [part,encode_apply]
  rcases h (loc i j) with hx|hx <;>
    rcases h (loc (i+3) j) with hy|hy <;>
    rcases h (loc (i+6) j) with hz|hz <;>
    rw [hx,hy,hz] <;> decide

theorem adj_small {x : R} (h : Small x) : Small (adj x) := by
  have t : ∀ i, ∃ k, conjugate (letter i) = letter k := by decide
  intro j
  obtain ⟨i,hx⟩ := h (-j)
  rw [adj_apply,hx]
  exact t i

theorem small_equal {x y : I} (a : ∃ k, x=letter k) (b : ∃ k, y=letter k)
    (h : project x=project y) : x=y := by
  have s : ∀ k l, project (letter k) = project (letter l) → letter k=letter l := by decide
  obtain ⟨k,rfl⟩ := a
  obtain ⟨l,rfl⟩ := b
  exact s k l h

theorem small_constant {x : R} (h : Small x) (f : Flat (proj x))
    (q : normE (total x) ≤ 167) : x=0 := by
  have c (s : C) := small_equal (h s) (h 0)
    (by simpa only [proj_apply] using f s 0)
  have t : total x = 37*x 0 := by
    change (∑ s, x s) = _
    calc
      _ = ∑ _ : C, x 0 := sum_congr rfl (fun j _ => c j)
      _ = _ := by simp [C,ZMod.card,nsmul_eq_mul]
  rw [t,sq_mul,show normE (37:I) = 1369 by decide] at q
  have z := (sq_eq (x 0)).mp (by have u := sq_nn (x 0); omega)
  ext i : 1
  exact (c i).trans z

def step (m : M) (a b : I) := project (phase (-m) * b - a)

-- A nontrivial rotation around a nonzero letter cannot complete
-- a cycle of three distinct letters in the projected alphabet.
theorem forced_cycle : ∀ (m : M) (h p q r : Fin 7),
    step m (letter p) (letter q) = step m (letter h) (letter h) →
    step m (letter q) (letter r) = step m (letter h) (letter h) →
    step m (letter h) (letter h) ≠ 0 → letter p=letter h := by
  decide

theorem from_flat {x : R} (h : Small x) (q : normE (total x) ≤ 167)
    {m : M} (f : ModFlat (move m x) x) : Rate x m := by
  have g (i : C) : step m (x i) (x (10*i)) = step m (x 0) (x 0) := by
    have t := f i 0
    simpa only [proj_apply,coeff_sub,move_at,mul_zero,step] using t
  by_cases c : step m (x 0) (x 0)=0
  · apply (fix_iff _ _).mp
    ext i : 1
    have s : ∀ m k, ∃ l, phase (-m)*letter k=letter l := by decide
    have s' : ∃ k, move m x i=letter k := by
      obtain ⟨k,hk⟩ := h (10*i)
      rw [move_at,hk]
      exact s m k
    apply small_equal s' (h i)
    have t := (g i).trans c
    rw [step,map_sub,sub_eq_zero] at t
    rwa [move_at]
  · have eq (i : C) : x i=x 0 := by
      have v := g i
      have w := g (10*i)
      obtain ⟨a,ha⟩ := h 0
      obtain ⟨p,hp⟩ := h i
      obtain ⟨l,hl⟩ := h (10*i)
      obtain ⟨r,hr⟩ := h (10*(10*i))
      rw [ha,hp,hl] at v
      rw [ha,hl,hr] at w
      rw [hp,ha]
      exact forced_cycle m a p l r v w (by rwa [← ha])
    have a : Flat (proj x) := by
      intro i j
      simp only [proj_apply,eq i,eq j]
    rw [small_constant h a q]
    exact rate_zero m

end
end Legendre.Trip.Phase
