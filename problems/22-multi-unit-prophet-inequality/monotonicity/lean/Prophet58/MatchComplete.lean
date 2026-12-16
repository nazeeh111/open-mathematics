import Prophet58.MatchRealize
import Prophet58.Seed

/-! A sharp characterization for layer matching. Both directions use
the full class of known laws. The obstruction is already present on
three points and even if the two denominators agree height by height. -/
namespace Prophet58.Match
noncomputable section
open IID MeasureTheory Real

theorem weigh {F G : Offer} (hq : G.q ≤ F.q) (hs : G.s ≤ F.s)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    F.q*a+(F.s-F.q)*b+(1-F.s)*c ≤ G.q*a+(G.s-G.q)*b+(1-G.s)*c := by
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hbc)]

theorem dominate {F G : Offer} (hq : G.q ≤ F.q) (hs : G.s ≤ F.s) (hh : F.h=G.h)
    (n j : ℕ) : F.value n j ≤ G.value n j := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    cases j with
    | zero => rw [F.value_zero,G.value_zero]
    | succ j =>
      rw [F.bellman,G.bellman,hh]
      dsimp only
      refine le_trans ?_ (weigh hq hs
        (max_le_max (le_add_of_nonneg_left zero_le_one) le_rfl)
        (max_le_max (add_le_add (le_add_of_nonneg_right G.premium.le) le_rfl) le_rfl))
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (max_le_max (ih j) (ih (j+1))) F.zero_pos.le)
        (mul_le_mul_of_nonneg_left
          (max_le_max (add_le_add le_rfl (ih j)) (ih (j+1))) F.mid_pos.le))
        (mul_le_mul_of_nonneg_left
          (max_le_max (add_le_add le_rfl (ih j)) (ih (j+1))) F.high_pos.le)

variable {k n N r d u : ℕ}

theorem levels {F G : Offer} (hh : F.h = G.h)
    (a : miss k (d+u) G.s = miss k r F.s)
    (b : miss k (d+u) G.q = miss k r F.q) :
    Matches k (k+r) (k+(d+u)) F.law G.law := by
  intro t ht
  unfold miss at a b
  rw [F.freq_eq ht,G.freq_eq ht,hh]
  by_cases h : t < 1
  · rw [if_pos h,if_pos h]
    linarith only [b]
  rw [if_neg h,if_neg h]
  by_cases e : t < 1+G.h
  · rw [if_pos e,if_pos e]
    linarith only [a]
  rw [if_neg e,if_neg e,Ternary.zero_capped,Ternary.zero_capped]

theorem Point.witness (P : Point k r d u) (hk : 0 < k) (hd : 0 < d)
    (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1)) :
    ∃ G : Offer, P.short.h = G.h ∧ Matches k (k+r) (k+(d+u)) P.short.law G.law ∧
      online P.short.law (k+r) k < online G.law (k+(d+u)) k := by
  obtain ⟨x,y,y0,yx,hx,hy,a,b⟩ := P.solution
  let G : Offer := ⟨x,y,P.other.h,y0,yx,hx.trans P.cap,P.other.premium⟩
  refine ⟨G,rfl,levels (F := P.short) (G := G) (d := d) (u := u) rfl a b,?_⟩
  exact (P.strict hk hd lo hi).trans_le
    (dominate (F := P.other) (G := G) hy.le hx.le rfl _ _)

/-- Parameter selection, including the case of a one-slot horizon
ratio that is arbitrarily close to an integer. -/
theorem obstruction (hk : 0 < k) (hn : k ≤ n) (hN : n < N)
    (bad : ¬(n=k ∨ k=1 ∧ n ∣ N)) :
    ∃ F G : Offer, F.h = G.h ∧ Matches k n N F.law G.law ∧
      online F.law n k < online G.law N k := by
  let r := n-k
  let R := N-k
  let u := R/(r+1)
  let d := R-u
  have a : n ≠ k := fun h => bad (Or.inl h)
  have hr : 0 < r := by unfold r; omega
  have hR : r < R := by unfold r R; omega
  have hu : 0 < u := Nat.div_pos hR (Nat.succ_pos r)
  have b : (r+1)*u ≤ R := Nat.mul_div_le _ _
  have c : u < R := by
    have h := Nat.mul_pos hr hu
    rw [Nat.add_mul,one_mul] at b
    omega
  have hd : 0 < d := by unfold d; omega
  have m : d+u=R := Nat.sub_add_cancel c.le
  have lo : (r+1)*u < d+u+1 := by rw [m];omega
  have hi : d+u+1 ≤ (r+1)*(u+1) := by
    have f := Nat.mod_add_div R (r+1)
    have h := Nat.mod_lt R (show 0 < r+1 by omega)
    rw [m,Nat.mul_add,mul_one]
    unfold u
    omega
  have nr : n=k+r := by unfold r; omega
  have nq : N=k+(d+u) := by rw [m]; unfold R; omega
  have cond (e : d+u+1=(r+1)*(u+1)) : 2 ≤ k := by
    by_cases hk2 : 2 ≤ k
    · exact hk2
    exfalso
    have i : k=1 := by omega
    apply bad
    refine Or.inr ⟨i,u+1,?_⟩
    rw [nr,nq,i,Nat.add_comm 1 r,Nat.add_comm 1 (d+u),e]
  obtain ⟨P⟩ := existence hk hr hu lo hi cond
  obtain ⟨G,h,e,f⟩ := P.witness hk hd lo hi
  rw [nr,nq]
  exact ⟨P.short,G,h,e,f⟩

theorem characterization (hk : 0 < k) (hn : k ≤ n) (hN : n < N) :
    Universal k n N ↔ n=k ∨ k=1 ∧ n ∣ N := by
  constructor
  · intro good
    by_contra h
    obtain ⟨F,G,_,a,b⟩ := obstruction hk hn hN h
    exact (not_le.mpr b) (good F.law G.law a)
  rintro (rfl|⟨rfl,m,e⟩)
  · exact full_match _ _
  rw [e,Nat.mul_comm n m]
  exact group (hk.trans_le hn)

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def ratio (L : Law) (n k : ℕ) :=
  sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n)

theorem ratio_eq (L : Law) (hn : k ≤ n) :
    ratio ν L n k = online L n k / prophet L n k := by
  rw [ratio,(seeded_optimal ν L n k).csSup_eq,original_prophet L hn]

theorem income_pos (L : Law) (hk : 0 < k) (hn : k ≤ n) : 0 < prophet L n k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk.trans_le hn).ne'
  exact L.positive.trans_le (prophet_min L j i)

theorem ratio_iff {F G : Law} (hk : 0 < k) (hn : k ≤ n) (hN : n < N)
    (e : Matches k n N F G) :
    ratio ν G N k ≤ ratio ν F n k ↔ online G N k ≤ online F n k := by
  rw [ratio_eq ν F hn,ratio_eq ν G (hn.trans hN.le),← e.equal,
    div_le_div_iff_of_pos_right (income_pos F hk hn)]

theorem ratio_classification (hk : 0 < k) (hn : k ≤ n) (hN : n < N) :
    (∀ F G : Law, Matches k n N F G → ratio ν G N k ≤ ratio ν F n k) ↔
      n=k ∨ k=1 ∧ n ∣ N := by
  rw [← characterization hk hn hN]
  exact ⟨fun h F G e => (ratio_iff ν hk hn hN e).mp (h F G e),
    fun h F G e => (ratio_iff ν hk hn hN e).mpr (h F G e)⟩

theorem strict_increase (hk : 0 < k) (hn : k ≤ n) (hN : n < N)
    (bad : ¬(n=k ∨ k=1 ∧ n ∣ N)) :
    ∃ F G : Offer, F.h = G.h ∧ Matches k n N F.law G.law ∧
      prophet F.law n k = prophet G.law N k ∧ ratio ν F.law n k < ratio ν G.law N k := by
  obtain ⟨F,G,h,e,f⟩ := obstruction hk hn hN bad
  exact ⟨F,G,h,e,e.equal,lt_of_not_ge (fun w => (not_le.mpr f) ((ratio_iff ν hk hn hN e).mp w))⟩

end
end Prophet58.Match
