import Weighted

namespace Avoidance

variable {S A : Type} [DecidableEq S]
variable {δ : S → A → S} {W R : List S} {q : S} {p : List A}
variable {B : List (List A)} {L D : Nat}

/-- Only blocks below the current mass can pay for returns to the target.
    An upper bound on their frequency improves the growth factor. -/
theorem sparse_mean {X : Type} (words : List X) (f hit : X → Nat) (t K j E : Nat)
    (lt : t < K) (low : ∀ u ∈ words, j ≤ f u) (jt : j ≤ t)
    (mean : count words f = words.length * t)
    (pay : ∀ u ∈ words, hit u = 0 ∨ (hit u = 1 ∧ K ≤ f u))
    (live : 0 < count words hit)
    (few : count words (fun u => if f u < t then 1 else 0) ≤ E * count words hit) :
    (E+1)*(K-t) ≤ E*(K-j) := by
  let down : X → Nat := fun u => if f u < t then 1 else 0
  have balance : count words (fun u => t + (K-t)*hit u) ≤
      count words (fun u => f u + (t-j)*down u) := by
    apply count_le
    intro u hu
    have := low u hu
    rcases pay u hu with a|⟨a,b⟩
    · rw [a,Nat.mul_zero]
      unfold down
      split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
    · rw [a,Nat.mul_one]
      omega
  rw [count_add words (fun _ => t) (fun u => (K-t)*hit u),count_const,
    count_add words f (fun u => (t-j)*down u),mean,count_mul,count_mul] at balance
  have scale : (K-t) * count words hit ≤ (t-j) * (E * count words hit) :=
    Nat.le_trans (Nat.le_of_add_le_add_left balance) (Nat.mul_le_mul_left (t-j) few)
  rw [← Nat.mul_assoc] at scale
  have gap := Nat.le_of_mul_le_mul_right scale live
  have split_gap : K-j = K-t+(t-j) := by omega
  rw [split_gap,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm E (t-j)]
  exact Nat.add_le_add (Nat.le_refl _) gap

namespace Law
variable (F : Law δ W R q p B L D)
include F

/-- The left side counts the blocks with a strict mass decrease.
    The right side charges only blocks taking the target into the current set. -/
def Rare (E : Nat) : Prop :=
  ∀ v, 0 < pre δ W q v → pre δ W q v < pre δ W q [] →
    count B (fun u => if pre δ W q (u++v) < pre δ W q v then 1 else 0) ≤
      E * count B (fun u => test (run δ q (u++v)) q)

theorem rare_drift {E : Nat} (rare : Rare (δ:=δ) (W:=W) (q:=q) (B:=B) E)
    (v : List A) (pos : 0 < pre δ W q v) (lt : pre δ W q v < pre δ W q []) :
    ∃ u ∈ B, pre δ W q (u++v) < pre δ W q v ∧
      (E+1)*(pre δ W q [] - pre δ W q v) ≤ E*(pre δ W q [] - pre δ W q (u++v)) := by
  let f := fun u => pre δ W q (u++v)
  let hit := fun u => test (run δ q (u++v)) q
  obtain ⟨a,ha,drop,_⟩ := F.drift v pos lt
  have pick (C : List (List A)) (nonempty : 0 < C.length) :
      ∃ u ∈ C, ∀ y ∈ C, f u ≤ f y := by
    induction C with
    | nil => simp at nonempty
    | cons x xs ih =>
      by_cases ok : 0 < xs.length
      · obtain ⟨b,hb,m⟩ := ih ok
        by_cases d : f x ≤ f b
        · refine ⟨x,by simp,fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl|e
          · exact Nat.le_refl _
          exact Nat.le_trans d (m _ e)
        · refine ⟨b,by simp [hb],fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl|e
          · omega
          exact m _ e
      · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst xs
        simp
  obtain ⟨u,hu,low⟩ := pick B F.size
  have small : f u < pre δ W q v := Nat.lt_of_le_of_lt (low _ ha) drop
  have forced : ∀ z ∈ B, hit z = 0 ∨ (hit z = 1 ∧ pre δ W q [] ≤ f z) := by
    intro z _
    by_cases h : run δ q (z++v) = q
    · refine Or.inr ⟨if_pos h,?_⟩
      apply count_le
      intro x _
      by_cases e : x = q
      · subst x; rw [h]; exact Nat.le_refl _
      · change test x q ≤ test _ q
        rw [show test x q = 0 from if_neg e]
        exact Nat.zero_le _
    · exact Or.inl (if_neg h)
  have live : 0 < pre δ R q v := by
    apply Nat.pos_of_ne_zero
    intro h
    have e : pre δ W q v = 0 := (pre_zero ..).mpr fun x hx =>
      (pre_zero ..).mp h x (F.live _ hx)
    omega
  have touched : 0 < count B hit := by
    have h := Nat.lt_of_lt_of_le (Nat.mul_pos F.size live) (F.spread v)
    apply Nat.pos_of_ne_zero
    intro e
    change 0 < D * count B hit at h
    rw [e,Nat.mul_zero] at h
    omega
  exact ⟨u,hu,small,sparse_mean B f hit _ _ _ _ lt low (Nat.le_of_lt small)
    (F.steady v) forced touched (rare v pos lt)⟩

theorem sparse_upper {E : Nat}
    (rare : Rare (δ:=δ) (W:=W) (q:=q) (B:=B) E)
    (a : Nat) (cap : pre δ W q [] * E^(a+1) < (E+1)^(a+1)) :
    ∃ w : List A, w.length ≤ p.length + (1+a)*L ∧ ∀ x, run δ x w ≠ q := by
  let M := pre δ W q
  let K := M []
  have finish : ∀ b (v : List A), M v < K →
      K * E^(b+1) < (E+1)^(b+1)*(K-M v) →
      ∃ z : List A, z.length ≤ v.length + b*L ∧ M z = 0 := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro v lt bound
      by_cases e : M v = 0
      · exact ⟨v,by omega,e⟩
      obtain ⟨u,hu,less,jump⟩ := F.rare_drift rare v (Nat.pos_of_ne_zero e) lt
      change (E+1)*(K-M v) ≤ E*(K-M (u++v)) at jump
      change M (u++v) < M v at less
      have main := Nat.lt_of_lt_of_le bound (by
        rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.mul_le_mul_left ((E+1)^b) jump)
      rw [Nat.pow_succ, ← Nat.mul_assoc K, Nat.mul_left_comm ((E+1)^b) E,
        Nat.mul_comm E, Nat.mul_assoc] at main
      have reduced : K * E^b < (E+1)^b * (K-M (u++v)) := by
        apply Nat.lt_of_not_ge
        intro no
        have h := Nat.mul_le_mul_right E no
        rw [Nat.mul_assoc K] at h
        omega
      cases b with
      | zero => simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at reduced; omega
      | succ b =>
        obtain ⟨z,lz,mz⟩ := ih b (Nat.lt_succ_self _) (u++v) (by omega) reduced
        have len := F.cost u hu
        refine ⟨z,?_,mz⟩
        rw [List.length_append] at lz
        rw [Nat.succ_mul]
        omega
  obtain ⟨v,lv,hv⟩ := F.start
  have hK : M v < K := hv
  obtain ⟨z,lz,mz⟩ := finish a v hK
    (Nat.lt_of_lt_of_le cap (by
      have z := Nat.mul_le_mul_left ((E+1)^(a+1)) (show 1 ≤ K - M v by omega)
      rw [Nat.mul_one] at z
      exact z))
  refine ⟨p++z,?_,fun x => ?_⟩
  · rw [List.length_append,Nat.add_mul,Nat.one_mul]
    omega
  · rw [run_app]; exact (pre_zero ..).mp mz _ (F.cover x)

omit F in
/-- A weighted preimage splits over the possible intermediate output states. -/
private theorem split_mass (nd : R.Nodup)
    (u v : List A) (closed : ∀ x ∈ W, run δ x u ∈ R) :
    pre δ W q (u++v) =
    count R (fun y => test (run δ y v) q * pre δ W y u) := by
  have e (y : S) : test (run δ y v) q * pre δ W y u =
      count W (fun x => test (run δ y v) q * test (run δ x u) y) :=
    (count_mul ..).symm
  simp only [e]
  rw [count_swap R W]
  apply count_congr
  intro x hx
  rw [run_app]
  let z := run δ x u
  have et : count R (fun y => test (run δ y v) q * test z y) =
      count R (fun y => test (run δ z v) q * test z y) := by
    apply count_congr
    intro y _
    by_cases same : z = y
    · rw [same]
    · rw [show test z y = 0 from if_neg same,Nat.mul_zero,Nat.mul_zero]
  rw [et,count_mul,count_test R nd,if_pos (closed x hx),Nat.mul_one]

/-- Per-output frequency bounds imply the same bound on every eligible
    suffix. No independence among the output indicators is assumed. -/
theorem pointwise {E : Nat} (nd : R.Nodup)
    (closed : ∀ u ∈ B, ∀ x ∈ W, run δ x u ∈ R)
    (rare : ∀ y ∈ R, pre δ W y [] < pre δ W q [] →
      count B (fun u => if pre δ W y u < pre δ W y [] then 1 else 0) ≤
        E * count B (fun u => test (run δ q u) y)) :
    Rare (δ:=δ) (W:=W) (q:=q) (B:=B) E := by
  intro v _ lt
  let flag := fun y => test (run δ y v) q
  let miss := fun u y => if pre δ W y u < pre δ W y [] then 1 else 0
  have bound : count B (fun u => if pre δ W q (u++v) < pre δ W q v then 1 else 0) ≤
      count B (fun u => count R (fun y => flag y * miss u y)) := by
    apply count_le
    intro u hu
    split
    next drop =>
      apply Nat.pos_of_ne_zero
      intro empty
      have before := split_mass (δ:=δ) (W:=W) (q:=q) nd [] v F.live
      rw [List.nil_append] at before
      have after := split_mass (δ:=δ) (W:=W) (q:=q) nd u v (closed u hu)
      rw [before,after] at drop
      apply Nat.not_le_of_lt drop
      apply count_le
      intro y hy
      have emp : flag y * miss u y = 0 := count_zero.mp empty _ hy
      by_cases e : pre δ W y u < pre δ W y []
      · rw [show miss u y = 1 from if_pos e,Nat.mul_one] at emp
        change flag y * _ ≤ flag y * _
        simp only [emp,Nat.zero_mul,Nat.le_refl]
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt e)
    next => exact Nat.zero_le _
  refine Nat.le_trans bound ?_
  have eq : count B (fun u => test (run δ q (u++v)) q) =
      count B (fun u => count R (fun y => flag y * test (run δ q u) y)) := by
    apply count_congr
    intro u hu
    have t := split_mass (δ:=δ) (W:=[q]) (q:=q) nd u v (by
      intro x hx
      have : x = q := by simpa using hx
      exact this.symm ▸ closed u hu _ F.marked)
    simpa only [flag,pre,count_cons,count_nil,Nat.add_zero] using t
  rw [eq,count_swap B R (fun u y => flag y * miss u y),
    count_swap B R (fun u y => flag y * test (run δ q u) y),← count_mul]
  apply count_le
  intro y hy
  by_cases hit : run δ y v = q
  · have ylt : pre δ W y [] < pre δ W q [] := by
      refine Nat.lt_of_le_of_lt ?_ lt
      apply count_le
      intro x _
      by_cases same : x = y
      · subst x
        change test y y ≤ test (run δ y v) q
        rw [hit]
        simp [test]
      · change test x y ≤ _
        rw [show test x y = 0 from if_neg same]
        exact Nat.zero_le _
    simp only [show flag y = 1 from if_pos hit,Nat.one_mul]
    exact rare y hy ylt
  · simp only [show flag y = 0 from if_neg hit,Nat.zero_mul,count_const,Nat.mul_zero,Nat.le_refl]

theorem output_bound {E : Nat} (nd : R.Nodup)
    (closed : ∀ u ∈ B, ∀ x ∈ W, run δ x u ∈ R)
    (rare : ∀ y ∈ R, pre δ W y [] < pre δ W q [] →
      count B (fun u => if pre δ W y u < pre δ W y [] then 1 else 0) ≤
        E * count B (fun u => test (run δ q u) y))
    (a : Nat) (cap : pre δ W q [] * E^(a+1) < (E+1)^(a+1)) :
    ∃ w : List A, w.length ≤ p.length + (1+a)*L ∧ ∀ x, run δ x w ≠ q :=
  F.sparse_upper (F.pointwise nd closed rare) a cap

end Law
end Avoidance
