import Lag.Cost
import Prophet58.CoinComplete

/-! The explicit square-root price. No hypotheses about roots or
splitting remain. The bound applies to every admissible tree. -/
namespace Prophet58.Lag
noncomputable section
open Coin Real
set_option maxHeartbeats 750000

variable {m : ℕ} {y q : ℝ} {T : Tree}

theorem factorization (G : Mesh m) (a : 0 ≤ y) (b : y < (m:ℝ)+2) :
    Coin.split (G.law y) :=
  recurse (fun _ => Complex.exists_root) (G.moments a b).1 (G.real_roots a b)

theorem explicit_price (h : 13 ≤ m+2) (hp : 0 < q) (hu : q < 1)
    (v : Valid (m+2) (1-q) (feedback m) (m+2) (m+2) T) :
    cost (m+2) T ≤
      399/1000*√(7*((m:ℝ)+2)/54*(1-q+q^2/4)+q) := by
  let G : Mesh m := ⟨q,hp,hu⟩
  let w := 7*((m:ℝ)+2)/54*(1-q+q^2/4)+q
  have k : 13 ≤ (m:ℝ)+2 := by exact_mod_cast h
  have e : 1/4 ≤ 1-q+q^2/4 := by
    linarith only [hu,sq_nonneg (q-1)]
  have l : saving ≤ w := by
    have t := mul_le_mul k e (by norm_num) (by positivity)
    unfold saving w
    linarith only [t,hp]
  have p : 0 < w := lt_of_lt_of_le (by unfold saving; norm_num) l
  have s : (399/1000*√w)^2 = coeff^2*w := by
    rw [mul_pow,sq_sqrt p.le,coeff]
  refine G.deletion (fun _ => Complex.exists_root) h
    (by change 0 < 399/1000*√w; positivity) ?_ ?_ le_rfl v
  · exact (mul_le_mul_of_nonneg_left l (sq_nonneg coeff)).trans_eq s.symm
  · apply le_of_eq
    apply Eq.trans _ s.symm
    change coeff^2*((1-q+q^2/4)*(7/54*((m:ℝ)+2))+q)=_
    unfold w
    ring

end
end Prophet58.Lag
