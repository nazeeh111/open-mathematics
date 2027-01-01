import Comparison.Settlement

/-! Combine separate kernel proofs for the time nodes. Each local
proof can live in its own file. Only the endpoints and arithmetic
totals are compared when the pieces are joined. -/
namespace Prophet58.Encounter.Wait.Integer
open MeasureTheory IID
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

variable {g : Grid} {t B C d f : ℤ} {X Y Z : List Block} {a b : Interval}
  {ls : List Interval} {r s u : Parcel} {p : StartData}

theorem three_nodes
    (sign : decide (0 < d ∧ 0 ≤ f) = true)
    (first : r.good g d f t B X X Y = true)
    (second : s.good g (2*d) f (t+d) B Y X Z = true)
    (third : u.good g d f (t+2*d) B Z Y Z = true) :
    (Interval.mk d f Y Z r s u).ok g t B X = true := by
  simp only [Interval.ok,Bool.and_eq_true]
  exact ⟨⟨⟨sign,first⟩,second⟩,third⟩

theorem walk_last (q : a.ok g t B X = true)
    (h : decide (t+2*a.width=g.T ∧ C=a.premium) = true) :
    walk g B t X [a] C = true := by
  rw [walk.eq_def,Bool.and_eq_true]
  exact ⟨q,h⟩

theorem walk_step (q : a.ok g t B X = true)
    (h : decide (a.premium ≤ C) = true)
    (e : walk g B (t+2*a.width) a.finish (b::ls) (C-a.premium) = true) :
    walk g B t X (a::b::ls) C = true := by
  rw [walk.eq_def,Bool.and_eq_true]
  refine ⟨q,?_⟩
  change (decide (a.premium ≤ C) && walk g B (t+2*a.width) a.finish (b::ls) (C-a.premium)) = true
  rw [Bool.and_eq_true]
  exact ⟨h,e⟩

theorem assemble (h : decide (0 ≤ C) = true)
    (i : p.ok g B X = true) (e : walk g B p.time X ls C = true) :
    valid g p B C X ls = true := by
  simp only [valid,Bool.and_eq_true]
  exact ⟨⟨h,i⟩,e⟩

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {k m P l v c : ℕ}

theorem Account.quantitative (q : Account g k P l v c B C (1/400))
    (e : Integer.valid g p B C X ls = true) (pm : P ≤ m+2) :
    Real.sqrt (((k:ℝ)+1)/(((k:ℝ)+m+2+1)*((k:ℝ)+m+2+1-(k+1)))) / (400*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  have scale {K M : ℝ} (hk : 0 < K) (hm : 0 < M) :
      Affine.size K M = M * Real.sqrt (K / ((K+M)*M)) := by
    unfold Affine.size
    rw [show K*M/(K+M) = M^2 * (K / ((K+M)*M)) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hm.le]
  refine lt_of_eq_of_lt ?_ (q.gap ν ν' e pm)
  rw [scale (by positivity) (by positivity),
    show (k:ℝ)+m+2+1-((k:ℝ)+1)=m+2 by ring,
    show (k:ℝ)+m+2+1=((k:ℝ)+1)+(m+2) by ring]
  field_simp
  ring

#print axioms assemble
#print axioms Account.quantitative
end Prophet58.Encounter.Wait.Integer
