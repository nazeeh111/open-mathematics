import Prophet58.RankStage

/-! Summing over all possible deleted ranks. Both branches at a shared
state use the same incoming mark law. -/
namespace Prophet58.Rank
noncomputable section

variable {M j b k m : ℕ} {q y w z p d r cap : ℝ} {s t : Tree} {v : Vec}
set_option maxHeartbeats 1200000

theorem price_both (M : ℝ) (g : Rule M y p w z d r) (q : ℝ)
    (A : Test) (j b : ℕ) :
    actual M q y p w z ≤
      mix p (w*price q A (j+1) b true+(M-w)*price q A (j+1) (b+1) true)
        ((M-z-d)*price q A (j+1) (b+1) false+z*price q A (j+1) b false) := by
  have e : (1-p)*(M-1-z)+(req p w z-y)=(1-p)*(M-z-d) := by
    unfold req mix
    linarith only [g.balance]
  rw [actual,e]
  refine (add_le_add (price_layer q A (j+1) b _ _)
    (price_layer q A (j+1) (b+1) _ _)).trans_eq ?_
  unfold mix
  ring

def credit (q y : ℝ) (b : ℕ) := if b=0 then q*y else 0

theorem settle (A : Test) (j b : ℕ) (q z : ℝ) :
    credit q z b+(if b=0 then 0 else z)*price q A (j+1) b false =
      z*price q A (j+1) b false := by
  by_cases e : b=0
  · simp [credit,price,e,mul_comm]
  simp [credit,e]

theorem dominate (hm : 2 ≤ M) (a : Legal M cap b y t) (u : Fits j b t)
    (h : State M b y v) (hj : 0 < j+b) (q : ℝ) (A : Test) :
    shorter M q y t + credit q y b ≤ projected M q A j b y v t := by
  induction u generalizing y v with
  | full b =>
    have z : credit q y b ≤ 0 ∨ b=0 := by
      by_cases e : b=0
      · exact .inr e
      exact .inl (by simp [credit,e])
    simp only [projected,avg,Nat.floor_natCast,fee_full,shorter,zero_add]
    exact z.resolve_right (by omega)
  | forced j c =>
    rw [projected,avg,← Nat.cast_succ,Nat.floor_natCast,fee_forced]
    have z := total hm a h (.forced _ _)
    rw [← Nat.cast_succ,Nat.floor_natCast] at z
    rw [z,credit,if_pos rfl,shorter,Nat.cast_succ]
    exact le_of_eq (by ring)
  | @step j b s t p w z hs ht il ir =>
    cases a with
    | step hy hu hp hc hq _ rule left right =>
      have g := next_rule hm hy hu hp hq left.range.1 left.range.2 rule
      have r := h.right g
      have f := h.left g
      have us := il left f (by omega)
      have ur := ir right r (by omega)
      simp only [credit,Nat.succ_ne_zero,if_false,add_zero] at us
      have x := take_score hm left f q A j
      have y₁ := pass_score hm right h g q A j
      have e := settle A j b q (feedback (M-2) w)
      have u := price_both M g q A j b
      rw [shorter,credit,if_neg (by omega),add_zero,projected,avg]
      simp only [posterior]
      dsimp only at y₁
      rw [x,y₁]
      have both := mix_mono hp.le hq.le us ur
      have eq : (1-p)*(credit q (feedback (M-2) w) b + (if b=0 then 0 else feedback (M-2) w)*price q A (j+1) b false) =
          (1-p)*(feedback (M-2) w*price q A (j+1) b false) := congrArg ((1-p)*·) e
      unfold mix at u both ⊢
      linarith only [u,both,eq]

end
end Prophet58.Rank
