import ChainArithmetic
import Mathlib.Data.List.OfFn

/-!
# Reading moves from integral chain geometry

Start with the four monotone coordinate arrays of a layout and their grid
divisibilities. On each wall the number of central tile widths has the same
residue at every vertex. Removing that residue recovers the endpoint charges
and, by subtraction, the signed moves. This direction uses one move per gap.
It makes no size claim for the resulting list.
-/
namespace PalletLoading.ChainRuns
open ChainOrder Chains

variable {a b W H l : ℕ} {u : Sides}

private theorem advances_ofFn {s : Fin l → ℤ} {v : Fin (l+1) → ℕ}
    (steps : ∀ i, 0 ≤ s i + (b : ℤ)*v i.castSucc ∧ 0 ≤ s i + (b : ℤ)*v i.succ) :
    Advances b (List.ofFn s) (List.ofFn v) := by
  induction l with
  | zero => simp [Advances, List.ofFn_succ]
  | succ l ih =>
    have rest := ih (s := fun i => s i.succ) (v := fun i => v i.succ)
      (fun i => steps i.succ)
    rw [List.ofFn_succ (f := s), List.ofFn_succ (f := v),
      List.ofFn_succ (f := fun i : Fin (l+1) => v i.succ)]
    rw [List.ofFn_succ (f := fun i : Fin (l+1) => v i.succ)] at rest
    exact ⟨(steps 0).1, (steps 0).2, rest⟩

private theorem recover_steps (L v : Fin (l+1) → ℕ)
    (first : L 0 = 0) (lm : Monotone L) (rm : Monotone (fun i => L i + b*v i)) :
    Feasible b (L (Fin.last l) + b*v (Fin.last l))
      (List.ofFn fun i : Fin l => (L i.succ : ℤ) - ↑(L i.castSucc + b*v i.castSucc)) := by
  refine ⟨List.ofFn v, advances_ofFn ?_, ?_⟩
  · intro i
    have le : i.castSucc ≤ i.succ := Nat.le_succ _
    have x := lm le
    have y := Int.ofNat_le.mpr (rm le)
    simp only [Int.natCast_add, Int.natCast_mul] at y ⊢
    omega
  · have shift := (Fin.sum_univ_succ (fun i => (L i : ℤ))).symm.trans
      (Fin.sum_univ_castSucc (fun i => (L i : ℤ)))
    rw [first, Int.natCast_zero, zero_add] at shift
    simp only [List.sum_ofFn, Nat.cast_sum, Int.natCast_add, Int.natCast_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, shift,
      Fin.sum_univ_castSucc (fun i => (v i : ℤ))]
    ring

/-- One axis supplies the common residue, the residual wall length and a
feasible signed list. Its signed gaps agree with the given coordinates. -/
theorem extract_axis {x y : ℤ} (ha : 0 < a) (bez : (a : ℤ)*x + (b : ℤ)*y = 1)
    (p q : Fin (l+1) → ℕ) (first : p 0 = 0) (last : q (Fin.last l) = W)
    (pm : Monotone p) (qm : Monotone q) (pq : ∀ i, p i ≤ q i)
    (left : ∀ i, a ∣ p i) (right : ∀ i, a ∣ W - q i) (center : ∀ i, b ∣ q i - p i) :
    ∃ f R, ∃ s : Fin l → ℤ, f < a ∧ W = f*b + a*R ∧ Feasible b R (List.ofFn s) ∧
      ∀ i, (p i.succ : ℤ) - q i.castSucc = (a : ℤ)*s i - ↑(f*b) := by
  let L i := p i/a
  let c i := (q i-p i)/b
  let v i := c i/a
  let r i := L i + b*v i
  let f := ((W : ℤ)*y % (a : ℤ)).toNat
  have pe (i) : p i = a*L i := (Nat.mul_div_cancel' (left i)).symm
  have breakq (i) : q i = c i % a * b + a*r i := by
    have cp : c i*b = q i-p i := Nat.div_mul_cancel (center i)
    have cq : c i % a + a*v i = c i := Nat.mod_add_div _ _
    calc
      q i = c i*b + a*L i := by rw [cp, ← pe, Nat.sub_add_cancel (pq i)]
      _ = (c i % a + a*v i)*b + a*L i := by rw [cq]
      _ = _ := by unfold r; ring
  have rem (i) : f = c i % a := by
    apply wall_residue (R := r i + (W-q i)/a) bez (Nat.mod_lt _ ha)
    have bound : q i ≤ W := (qm (Fin.le_last i)).trans last.le
    rw [Nat.mul_add, ← Nat.add_assoc, ← breakq, Nat.mul_div_cancel' (right i),
      Nat.add_sub_of_le bound]
  have qe (i) : q i = f*b + a*r i := by rw [rem i, ← breakq]
  have lm : Monotone L := fun _ _ h => Nat.div_le_div_right (pm h)
  have rm : Monotone r := by
    intro i j hij
    have h := qm hij
    rw [qe i, qe j] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) ha
  refine ⟨f, r (Fin.last l), fun i => (L i.succ : ℤ) - r i.castSucc, ?_,
    last.symm.trans (qe _), recover_steps L v ?_ lm rm, ?_⟩
  · rw [rem 0]
    exact Nat.mod_lt _ ha
  · simp [L, first]
  · intro i
    rw [pe, qe, Int.natCast_mul, Int.natCast_add, Int.natCast_mul a]
    ring

/-- All gap dimensions and the original order of the two sets of increments
are preserved. -/
structure Encoding (a b : ℕ) (D : Layout W H l) where
  f : ℕ
  d : ℕ
  R : ℕ
  T : ℕ
  step : Fin l → Move
  hf : f < a
  hd : d < b
  hw : W = f*b+a*R
  hh : H = d*a+b*T
  sign : ∀ i, Sign a b f d (step i)
  order : Realizable a b R T (List.ofFn step)
  dim : ∀ i, (D.gap i).w = width a b f (step i) ∧ (D.gap i).h = height a b d (step i)

theorem extract_moves (ha : 0 < u.a) (hb : 0 < u.b) (bez : u.Bezout)
    (D : Layout W H l) (h : D.Divisibility u.a u.b) : Nonempty (Encoding u.a u.b D) := by
  obtain ⟨f,R,s,hf,hw,fx,gx⟩ :=
    extract_axis ha bez D.p D.q D.p_zero D.q_last D.pm D.qm D.pq h.p h.q h.x
  obtain ⟨d,T,t,hd,hh,fy,gy⟩ :=
    extract_axis hb bez.flip D.z D.w D.z_zero D.w_last D.zm D.wm D.zw h.z h.w h.y
  refine ⟨⟨f,d,R,T,fun i => (s i,t i),hf,hd,hw,hh,?_,?_,?_⟩⟩
  · intro i
    have y : (D.w i.castSucc : ℤ) - D.z i.succ = ↑(d*u.a) - (u.b : ℤ)*t i := by
      have step := gy i
      change (D.z i.succ : ℤ) - D.w i.castSucc = (u.b : ℤ)*t i - ↑(d*u.a) at step
      omega
    have sign := (Chains.sign_iff _ _ _ _).mp (D.sign i)
    rw [gx, y] at sign
    exact sign
  · unfold Realizable
    rw [List.map_ofFn, List.map_ofFn]
    exact ⟨fx,fy⟩
  · intro i
    have x := gx i
    have y := gy i
    change (D.z i.succ : ℤ) - D.w i.castSucc = (u.b : ℤ)*t i - ↑(d*u.a) at y
    simp only [Layout.gap, width, height]
    omega

#print axioms extract_axis
#print axioms extract_moves

end PalletLoading.ChainRuns
