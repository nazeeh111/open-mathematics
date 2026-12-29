import CutPrograms
import ChainTree

namespace PalletLoading.Cuts
open PalletLoading PalletLoading.Cuts PalletLoading.ChainRuns PalletLoading.Chains

variable {a b W H n k A B u v d J r : ℕ}

private theorem turn (p : Certified a b W H n k) : Certified a b H W n k := by
  induction p with
  | empty => exact .empty
  | @chain W H l n k D aligned m t _ depth mass ih =>
    refine .chain D.transpose ?_ m t ih depth ?_
    · rcases aligned with ab|ba
      · exact .inr (D.transpose_div ab)
      · exact .inl (D.transpose_div ba)
    · have eq (i : Fin l) : area (D.transpose.gap i) = area (D.gap i) := Nat.mul_comm _ _
      simpa only [eq,Nat.mul_comm H W] using mass

theorem originalProgram
    (posA : 0 < A) (posB : 0 < B) (posu : 0 < u) (posv : 0 < v)
    (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J) (mod3 : r%3=2) (small : r≤b-2)
    (tiles : (u/u.gcd v=3 ∧ v/u.gcd v=b) ∨ (u/u.gcd v=b ∧ v/u.gcd v=3))
    (walls : (A/u.gcd v=3*J*b+1 ∧ B/u.gcd v=3*b+r) ∨
      (A/u.gcd v=3*b+r ∧ B/u.gcd v=3*J*b+1))
    (n : ℕ) (limit : Option ℕ) :
    (∃ program, verify A B u v n program limit=true) ↔
       0<n ∧ n≤J*(3*b+r) ∧ (∀ j, limit=some j → 1≤j) := by
  have s : Side b := ⟨by omega,by omega⟩
  constructor
  · rintro ⟨pr,ok⟩
    exact program_bound (J:=J) s mod3 small ok tiles walls
  · intro cond
    have ok := (pair_accepts side hd hj mod3 small n limit).mpr cond
    simp only [verify, s.gcd, Nat.div_one, Bool.and_eq_true] at ok
    obtain ⟨c,k,hc,t,hk⟩ := accept_sound ok.2
    refine (verify_iff posA posB posu posv cond.1 limit).mpr ⟨c,k,hc,?_,hk⟩
    rcases tiles with ⟨e,f⟩|⟨e,f⟩ <;> rcases walls with ⟨x,y⟩|⟨x,y⟩ <;> rw [e,f,x,y]
    · exact t
    · exact turn t
    · exact t.flip
    · exact (turn t).flip

private theorem tileSwap : RealPacks W H a b n ↔ RealPacks W H b a n := by
  constructor <;> rintro ⟨w,h,orient,fit⟩ <;> exact ⟨w,h,fun i => (orient i).symm,fit⟩

private theorem boardSwapOne (p : RealPacks W H a b n) : RealPacks H W a b n := by
  rw [real_iff_nat] at p ⊢
  obtain ⟨w,h,x,y,o,f,g⟩ := p
  refine ⟨h,w,y,x,?_,fun i => (f i).symm,?_⟩
  · intro i
    rcases o i with m|m
    · exact Or.inr m.symm
    · exact Or.inl m.symm
  · intro i j ne
    have := g i j ne
    omega

private theorem boardSwap : RealPacks W H a b n ↔ RealPacks H W a b n :=
  ⟨boardSwapOne,boardSwapOne⟩

theorem originalReal
    (posu : 0 < u) (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (mod3 : r%3=2) (small : r≤b-2)
    (tiles : (u/u.gcd v=3 ∧ v/u.gcd v=b) ∨ (u/u.gcd v=b ∧ v/u.gcd v=3))
    (walls : (A/u.gcd v=3*J*b+1 ∧ B/u.gcd v=3*b+r) ∨
      (A/u.gcd v=3*b+r ∧ B/u.gcd v=3*J*b+1))
    (n : ℕ) :
    RealPacks A B u v n ↔ n ≤ J*(3*b+r) + (if 2≤J ∧ 5≤r then 1 else 0) := by
  have t := (separation side hd hj mod3 small n).2.2
  rw [normalize_gcd posu]
  rcases tiles with ⟨e,f⟩|⟨e,f⟩ <;> rcases walls with ⟨x,y⟩|⟨x,y⟩ <;> rw [e,f,x,y]
  · exact t
  · exact boardSwap.trans t
  · exact tileSwap.trans t
  · exact tileSwap.trans (boardSwap.trans t)

#print axioms originalProgram
#print axioms originalReal
#print axioms PalletLoading.Cuts.separation
#print axioms PalletLoading.Cuts.program_iff
#print axioms PalletLoading.ChainRuns.verify_sound
#print axioms PalletLoading.ChainRuns.verify_iff
#print axioms PalletLoading.ChainRuns.verify_tree_iff
end PalletLoading.Cuts
