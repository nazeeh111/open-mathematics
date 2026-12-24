import ExtraRow
import SharpRecovery

/-! The extra row and majority orientation improve the admissible relative
disturbance to sqrt(2/5) in odd signal dimension. -/
namespace CriticalFrames.Geometry.Recovery
noncomputable section
open Finset Extension

abbrev Signs (n : ℕ) := Fin n → Bool
variable {m n : ℕ} {a : ℝ} {A : ArrayR n m}

def diff (s t : Signs n) := univ.filter (fun i => s i ≠ t i)
def rev (s : Signs n) : Signs n := fun i => !(s i)

theorem diff_rev (s t : Signs n) : diff s (rev t) = (diff s t)ᶜ := by
  ext i
  simp only [diff,mem_filter,mem_univ,true_and,mem_compl,rev]
  cases s i <;> cases t i <;> decide

theorem diff_comm (s t : Signs n) : diff s t = diff t s := by
  ext i
  simp only [diff,mem_filter,ne_comm]

theorem even_total (s t u : Signs n) :
    ∃ k, (diff s t).card + (diff s u).card + (diff t u).card = 2*k := by
  suffices ∀ T : Sites n, ∃ k, (T.filter (fun i => s i ≠ t i)).card +
      (T.filter (fun i => s i ≠ u i)).card + (T.filter (fun i => t i ≠ u i)).card = 2*k
    from this univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨k,hk⟩ := ih
    have ne (p : Fin n → Prop) [DecidablePred p] : i ∉ T.filter p :=
      fun e => hi (mem_filter.mp e).1
    simp only [ne_eq] at hk
    rw [filter_insert,filter_insert,filter_insert]
    cases s i <;> cases t i <;> cases u i <;>
      simp only [ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
        not_false_eq_true,if_true,if_false,card_insert_of_not_mem (ne _)] <;>
      first | exact ⟨k,by omega⟩ | exact ⟨k+1,by omega⟩

def signed (A : ArrayR n m) (s : Signs n) (x : Vec m) : Vec n :=
  fun i => if s i then -ip (A i) x else ip (A i) x

lemma rev_signed (s : Signs n) (x : Vec m) :
    signed A (rev s) (-x) = signed A s x := by
  funext i
  have neg : ip (A i) (-x) = -ip (A i) x := by
    rw [← neg_one_smul ℝ x,ip_smul,neg_one_mul]
  simp only [signed,rev,neg]
  cases s i <;> simp

lemma diff_sum (s t : Signs n) (x z : Vec m) :
    ∑ i ∈ diff s t, ip (A i) (x+z)^2 ≤ sq (signed A s x - signed A t z) := by
  rw [sq_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (diff s t))
    (fun _ _ _ => sq_nonneg _))
  apply le_of_eq
  refine sum_congr rfl ?_
  intro i hi
  have ne : s i ≠ t i := (mem_filter.mp hi).2
  simp only [ip_add,Pi.sub_apply,signed]
  cases e : s i <;> cases f : t i <;> simp [e,f] at ne ⊢
  ring

lemma pair_bound (h : Stable A a) {s t : Signs n} (hs : m ≤ (diff s t).card)
    (x z : Vec m) : a * sq (x+z) ≤ sq (signed A s x - signed A t z) := by
  refine le_trans ?_ (diff_sum s t x z)
  obtain ⟨B,hb,he⟩ := exists_subset_card_eq hs
  exact (h.bound B he _).trans
    (sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => sq_nonneg _)

lemma weighted_input (x z w : Vec m) :
    4*(3*sq x + 3*sq z + 4*sq w) ≤
      18*sq (x+z)+12*sq (x+w)+12*sq (z+w) := by
  have hp := sq_ge ((3:ℝ) • x + (3:ℝ) • z + (2:ℝ) • w)
  simp only [sq,ip_add,add_ip,smul_ip,ip_smul] at hp ⊢
  linarith only [hp]

lemma weighted_data (x z w : Vec n) :
    9*sq (x-z)+12*sq (x-w)+12*sq (z-w) ≤ 10*(3*sq x+3*sq z+4*sq w) := by
  have hp := sq_ge ((3:ℝ) • x + (3:ℝ) • z + (4:ℝ) • w)
  simp only [sq,ip_add,add_ip,smul_ip,ip_smul,sub_ip,ip_sub] at hp ⊢
  linarith only [hp]

def fits (A : ArrayR n m) (a : ℝ) (y : Vec n) (s : Signs n) :=
  ∃ x : Vec m, 5*sq (signed A s x - y) < 2*a*sq x

lemma fits_rev {y : Vec n} {s : Signs n} (h : fits A a y s) : fits A a y (rev s) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨-x,by rw [rev_signed,neg_sq_vec]; exact hx⟩

lemma no_large (h : Stable A a) {y : Vec n} {s t u : Signs n}
    (hs : fits A a y s) (ht : fits A a y t) (hu : fits A a y u)
    (e : m < (diff s t).card) (f : m ≤ (diff s u).card) (g : m ≤ (diff t u).card) :
    False := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨z,hz⟩ := ht
  obtain ⟨w,hw⟩ := hu
  have d := weighted_data (signed A s x-y) (signed A t z-y) (signed A u w-y)
  simp only [sub_sub_sub_cancel_right] at d
  have b := (h.extra e (x+z)).trans (diff_sum s t x z)
  have c := pair_bound h f x w
  have k := pair_bound h g z w
  have r := mul_le_mul_of_nonneg_left (weighted_input x z w) h.pos.le
  linarith only [hx,hz,hw,d,b,c,k,r]

lemma no_triangle (h : Stable A a) (odd : m%2=1) {y : Vec n} {s t u : Signs n}
    (hs : fits A a y s) (ht : fits A a y t) (hu : fits A a y u)
    (e : m ≤ (diff s t).card) (f : m ≤ (diff s u).card) (g : m ≤ (diff t u).card) :
    False := by
  obtain ⟨k,hk⟩ := even_total s t u
  by_cases p : m < (diff s t).card
  · exact no_large h hs ht hu p f g
  by_cases q : m < (diff s u).card
  · exact no_large h hs hu ht q e (by rwa [diff_comm])
  exact no_large h ht hu hs (by omega) (by rwa [diff_comm]) (by rwa [diff_comm])

def turn (u s : Signs n) (m : ℕ) : Signs n :=
  if m ≤ (diff u s).card then rev s else s

def rotate (u s : Signs n) (x : Vec m) : Vec m :=
  if m ≤ (diff u s).card then -x else x

lemma turned (u s : Signs n) (x : Vec m) :
    signed A (turn u s m) (rotate u s x) = signed A s x := by
  simp only [turn,rotate]
  split
  · exact rev_signed _ _
  · rfl

lemma oriented (hn : n+1=2*m) (u s : Signs n) :
    m ≤ (diff (turn u s m) (rev u)).card := by
  rw [diff_rev,card_compl,Fintype.card_fin,diff_comm]
  unfold turn
  split
  · rw [diff_rev,card_compl,Fintype.card_fin]
    have hh := card_le_univ (diff u s)
    rw [Fintype.card_fin] at hh
    omega
  · omega

lemma compatible (h : Stable A a) (odd : m%2=1) (hn : n+1=2*m)
    {y : Vec n} {s t u : Signs n}
    (hs : fits A a y s) (ht : fits A a y t) (hu : fits A a y u)
    (x z : Vec m) :
    a*sq (rotate u s x - rotate u t z) ≤ sq (signed A s x - signed A t z) := by
  have sf : fits A a y (turn u s m) := by
    unfold turn
    split
    · exact fits_rev hs
    · exact hs
  have tf : fits A a y (turn u t m) := by
    unfold turn
    split
    · exact fits_rev ht
    · exact ht
  have hne : ¬ m ≤ (diff (turn u s m) (turn u t m)).card :=
    fun he => no_triangle h odd sf tf (fits_rev hu) he (oriented hn u s) (oriented hn u t)
  have many : m ≤ (diff (turn u s m) (rev (turn u t m))).card := by
    rw [diff_rev,card_compl,Fintype.card_fin]
    omega
  have b := pair_bound h many (rotate u s x) (-(rotate u t z))
  rwa [rev_signed,turned,turned,←sub_eq_add_neg] at b

def actual (A : ArrayR n m) (x : Vec m) : Signs n :=
  fun i => decide (ip (A i) x < 0)

lemma actual_value (x : Vec m) : signed A (actual A x) x = amplitude A x := by
  funext i
  simp only [signed,actual,decide_eq_true_eq,amplitude]
  split
  · exact (abs_of_neg (by assumption)).symm
  · exact (abs_of_nonneg (by linarith)).symm

lemma odd_center (h : Stable A a) (odd : m%2=1) (hn : n+1=2*m) (y : Vec n) :
    ∃ z : Vec m, ∀ x, 5*sq (amplitude A x-y) < 2*a*sq x →
      a * delta x z ≤ sq (amplitude A x-y) := by
  classical
  let yes (x : Vec m) := 5*sq (amplitude A x-y) < 2*a*sq x
  by_cases he : ∃ x,yes x
  · obtain ⟨u,hu⟩ := he
    let I := {x // yes x}
    let X (i : I) := rotate (actual A u) (actual A i.val) i.val
    let Y (i : I) := amplitude A i.val-y
    have ok (x : Vec m) (hx : yes x) : fits A a y (actual A x) :=
      ⟨x,by rw [actual_value]; exact hx⟩
    have bound (i j : I) : a * sq (X i-X j) ≤ sq (Y i-Y j) := by
      have b := compatible h odd hn (ok i.val i.property) (ok j.val j.property)
          (ok u hu) i.val j.val
      unfold X Y
      rw [sub_sub_sub_cancel_right]
      rwa [actual_value,actual_value] at b
    obtain ⟨z,hz⟩ := one_point h.pos bound
    refine ⟨z,?_⟩
    intro x hx
    have e : a*sq (rotate (actual A u) (actual A x) x - z) ≤ sq (amplitude A x-y) :=
      hz ⟨x,hx⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h.pos.le) e
    unfold rotate
    split
    · rw [show -x-z = -(x+z) from by simp [sub_eq_add_neg,add_comm],neg_sq_vec]
      exact min_le_right _ _
    · exact min_le_left _ _
  · exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩

/-- A single decoder works throughout the relative range in odd dimension. -/
theorem sharp_odd (A : ArrayR n m) (count : n+1=2*m) (odd : m%2=1)
    (ha : 0 < a) (certificate : ∀ S : Sites n, S.card=m → ∀ x : Vec m,
      a * (∑ j, x j ^ 2) ≤ ∑ i ∈ S, (∑ j, A i j * x j)^2) :
    ∃ D : Vec n → Vec m, D 0 = 0 ∧ ∀ y x,
      5 * sq (amplitude A x - y) < 2*a*sq x →
        a * min (sq (x-D y)) (sq (x+D y)) ≤ sq (amplitude A x - y) := by
  classical
  have h : Stable A a := ⟨by omega,ha,by simpa only [Bound,ip,sq_sum] using certificate⟩
  let D (y : Vec n) := if y=0 then 0 else Classical.choose (odd_center h odd count y)
  refine ⟨D,by simp [D],?_⟩
  intro y x hx
  by_cases hy : y=0
  · rw [hy,sub_zero] at hx
    have b : a*sq x ≤ sq (amplitude A x) := by
      obtain ⟨B,_,hb⟩ := h.extend (S:=∅) (by simp)
      rw [sq_sum (amplitude A x)]
      simp only [amplitude,sq_abs]
      exact (h.bound _ hb x).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => sq_nonneg _)
    exfalso
    linarith only [hx,b,sq_ge (amplitude A x)]
  · simp only [D,if_neg hy]
    exact Classical.choose_spec (odd_center h odd count y) x hx

end
end CriticalFrames.Geometry.Recovery
#print axioms CriticalFrames.Geometry.Recovery.sharp_odd
