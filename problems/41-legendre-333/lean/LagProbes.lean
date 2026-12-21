import Legendre
import Mathlib.Tactic.Abel

/-!
An integer test at length 333. The upper bounds are stated in the
time domain. No spectrum, multiplier or projection is fixed.
-/
namespace Legendre.Lag
open Finset
abbrev R := ZMod 333

def energy (x : R → ℤ) := ∑ i, (x i)^2

def Shape (f : R → ℤ) : Prop :=
  f 0 = 0 ∧ (∀ i, f (-i) = f i) ∧ ∑ i, f i = 0

def fourth (m : ℤ) (f : R → ℤ) : Prop :=
  m^2 * energy (corr f) ≤ 167^2 * energy f

theorem corr_even (f : R → ℤ) (i : R) : corr f (-i) = corr f i := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun x => f x * f (x + -i))]
  simp [add_assoc, mul_comm]

theorem sum_corr (f : R → ℤ) : ∑ s, corr f s = (∑ i, f i)^2 := by
  simp only [corr]
  rw [sum_comm, pow_two, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact congrArg (f i * ·) (Equiv.sum_comp (Equiv.addLeft i) f)

private theorem int_bound (t : ℤ) : -t ≤ t^2 := by
  have h : 0 ≤ t * (t+1) := by
    rcases le_or_gt 0 t with h|h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith

theorem fourth_lower {f : R → ℤ} (hf : Shape f) :
    energy f ^ 2 + energy f ≤ energy (corr f) := by
  have h0 : corr f 0 = energy f := by simp [corr, energy, sq]
  have z : ∑ s, corr f s = 0 := by rw [sum_corr, hf.2.2]; norm_num
  have h : ∑ s, ((if s = (0:R) then energy f ^ 2 + energy f else 0) -
                  corr f s) ≤ energy (corr f) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : i=0
    · simp [h,h0]
    · simpa [h] using int_bound (corr f i)
  simpa only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, z, sub_zero] using h

theorem small {m : ℤ} (hm : 56 ≤ m) {f : R → ℤ} (hf : Shape f)
    (h : fourth m f) : energy f ≤ 7 := by
  have h1 := fourth_lower hf
  have h2 : 56^2 ≤ m^2 := by nlinarith
  have h3 : 0 ≤ energy (corr f) := sum_nonneg fun _ _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  unfold fourth at h
  by_contra! hw
  have h5 : 8 ≤ energy f := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ energy f by omega)]

def atom (a : R) (s : R) : ℤ := if s=a then 1 else 0

def wave (a b : R) (s : R) : ℤ := atom a s + atom (-a) s - atom b s - atom (-b) s

def Apart (a b : R) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b

theorem wave_sum (a b : R) : ∑ i, wave a b i = 0 := by
  simp [wave, atom, sum_add_distrib, sum_sub_distrib]

theorem wave_dot (a b : R) (x : R → ℤ) :
    ∑ i, wave a b i * x i = x a + x (-a) - x b - x (-b) := by
  simp [wave, atom, add_mul, sub_mul, ite_mul, sum_add_distrib, sum_sub_distrib]

theorem wave_even (a b i : R) : wave a b (-i) = wave a b i := by
  simp only [wave, atom, neg_eq_iff_eq_neg, neg_neg]
  ring

theorem twice (a : R) (ha : a ≠ 0) : a ≠ -a := by
  intro h
  have e : a + a = 0 := by rw [← eq_neg_iff_add_eq_zero]; exact h
  apply ha
  calc
    a = 167 * (a+a) := by rw [← two_mul, ← mul_assoc, show (167:R)*2=1 by decide, one_mul]
    _ = 0 := by rw [e, mul_zero]

private theorem eq_neg_comm {a b : R} : a = -b ↔ b = -a := by
  constructor <;> intro h <;> rw [h, neg_neg]

theorem wave_values {a b : R} (h : Apart a b) :
    wave a b a = 1 ∧ wave a b b = -1 := by
  have x := twice a h.1
  have y := twice b h.2.1
  have z : b ≠ -a := fun e => h.2.2.2 ((eq_neg_comm).mp e)
  simp [wave, atom, x, y, h.2.2.1, h.2.2.2, Ne.symm h.2.2.1, z]

theorem wave_energy {a b : R} (h : Apart a b) : energy (wave a b) = 4 := by
  simp only [energy, sq, wave_dot, wave_even, (wave_values h).1, (wave_values h).2]
  norm_num

theorem positive {x : R → ℤ} (h : ∑ i, x i = 0) (hn : x ≠ 0) :
    ∃ i, 0 < x i := by
  by_contra! h0
  apply hn
  funext i
  change x i = 0
  by_contra e
  have g : ∑ j, x j < ∑ _ : R, (0:ℤ) :=
    sum_lt_sum (fun j _ => h0 j) ⟨i, mem_univ _, lt_of_le_of_ne (h0 i) e⟩
  simp [h] at g

theorem subwave {f : R → ℤ} (hf : Shape f) (hn : f ≠ 0) :
    ∃ a b, Apart a b ∧ Shape (f-wave a b) ∧
      energy (f-wave a b) + 4 ≤ energy f := by
  obtain ⟨a,ha⟩ := positive hf.2.2 hn
  obtain ⟨b,hb⟩ := positive (x := -f) (by simp [hf.2.2]) (by simpa using hn)
  simp only [Pi.neg_apply] at hb
  have h : Apart a b := by
    refine ⟨?_,?_,?_,?_⟩
    · intro e; rw [e,hf.1] at ha; omega
    · intro e; rw [e,hf.1] at hb; omega
    · intro e; rw [e] at ha; omega
    · intro e; rw [e,hf.2.1] at ha; omega
  refine ⟨a,b,h,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · simp [wave, atom, hf.1, Ne.symm h.1, Ne.symm h.2.1, h.1, h.2.1]
    · intro i; simp only [Pi.sub_apply,hf.2.1,wave_even]
    · simp [sum_sub_distrib, hf.2.2, wave_sum]
  · have e : energy (f-wave a b) =
        energy f + energy (wave a b) - 2 * ∑ i, wave a b i * f i := by
      simp only [energy, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [e, wave_energy h, wave_dot, hf.2.1, hf.2.1]
    omega

theorem support {f : R → ℤ} (hf : Shape f) (hn : f ≠ 0) (he : energy f ≤ 7) :
    ∃ a b, Apart a b ∧ f = wave a b := by
  obtain ⟨a,b,h,hx,j⟩ := subwave hf hn
  refine ⟨a,b,h,sub_eq_zero.mp ?_⟩
  by_contra ne
  obtain ⟨c,d,_,_,g⟩ := subwave hx ne
  have u : 0 ≤ energy (f-wave a b-wave c d) := sum_nonneg fun _ _ => sq_nonneg _
  omega

private theorem sep {a b : R} (hab : a ≠ b) (hop : a ≠ -b)
    (h₁ : b ≠ 3*a) (h₂ : b ≠ -(3*a)) :
    a + a ≠ a+b ∧ a + a ≠ -(a+b) ∧ a + a ≠ a-b ∧ a + a ≠ -(a-b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun e => hab (add_left_cancel e)
  · intro e
    apply h₂
    calc
      b = -(a+b) * (-1) - a := by ring
      _ = -(3*a) := by rw [← e]; ring
  · intro e
    apply hop
    rw [sub_eq_add_neg] at e
    exact add_left_cancel e
  · intro e
    apply h₁
    calc
      b = -(a-b) + a := by ring
      _ = 3*a := by rw [← e]; ring

private theorem shift_atom (a b s : R) : atom a (b+s) = atom (a-b) s := by
  simp only [atom, eq_sub_iff_add_eq', add_comm]

def masses (a b : R) (s : R) : ℤ := 4*atom 0 s +
  (atom (a+a) s + atom (-(a+a)) s) + (atom (b+b) s + atom (-(b+b)) s) -
  2*(atom (a+b) s + atom (-(a+b)) s + atom (a-b) s + atom (-(a-b)) s)

theorem wave_corr (a b s : R) : corr (wave a b) s = masses a b s := by
  change (∑ i, wave a b i * wave a b (i+s)) = _
  rw [wave_dot a b (fun i => wave a b (i+s))]
  simp only [wave, shift_atom, masses, sub_self, sub_neg_eq_add, neg_add_cancel,
    show -a + b = -(a-b) by ring,
    show -a - a = -(a+a) by ring, show -b - b = -(b+b) by ring,
    show -b-a = -(a+b) by ring, show -a-b = -(a+b) by ring,
    show b + -a = -(a-b) by ring, show -b+a = a-b by ring,
    show b-a = -(a-b) by ring, show a + -b = a-b by ring,
    show b+a=a+b by ring]
  ring

private theorem disjoint_energy {a b : R} (ha : Apart a b)
    (p : b ≠ 3*a) (q : b ≠ -(3*a)) (u : a ≠ 3*b) (v : a ≠ -(3*b)) :
    36 ≤ energy (corr (wave a b)) := by
  let D := corr (wave a b)
  have base : D 0 = 4 := by
    simpa [D, corr, energy, sq] using wave_energy ha
  have even (i : R) : D (-i) = D i := corr_even _ _
  have exact_sum : energy D = 4*D 0 + 2*D (a+a) + 2*D (b+b)
      - 4*D (a+b) - 4*D (a-b) := by
    have e : energy D = ∑ i, masses a b i * D i :=
      sum_congr rfl fun i _ => by rw [sq, ← wave_corr]
    rw [e]
    simp only [masses, atom, add_mul, sub_mul, mul_assoc, ite_mul, zero_mul,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true, even]
    ring
  obtain ⟨x₁,x₂,x₃,x₄⟩ := sep ha.2.2.1 ha.2.2.2 p q
  obtain ⟨y₁,y₂,y₃,y₄⟩ := sep (Ne.symm ha.2.2.1)
    (show b ≠ -a from fun e => ha.2.2.2 (eq_neg_comm.mp e)) u v
  rw [show b+a=a+b by ring] at y₁ y₂
  rw [show b-a=-(a-b) by ring, neg_neg] at y₄
  rw [show b-a=-(a-b) by ring] at y₃
  have aa : 1 ≤ D (a+a) := by
    unfold D
    rw [wave_corr]
    simp only [masses, atom, if_neg x₁, if_neg x₂, if_neg x₃, if_neg x₄, if_true]
    split_ifs <;> norm_num
  have bb : 1 ≤ D (b+b) := by
    unfold D
    rw [wave_corr]
    simp only [masses, atom, if_neg y₁, if_neg y₂, if_neg y₃, if_neg y₄, if_true]
    split_ifs <;> norm_num
  have ab : D (a+b) ≤ -2 := by
    have z : a+b ≠ 0 := mt eq_neg_of_add_eq_zero_left ha.2.2.2
    have X : a+b ≠ -(a+a) := fun e => x₂ (eq_neg_comm.mp e)
    have Y : a+b ≠ -(b+b) := fun e => y₂ (eq_neg_comm.mp e)
    unfold D
    rw [wave_corr]
    simp only [masses, atom, if_neg z, if_neg (Ne.symm x₁), if_neg (Ne.symm y₁),
      if_neg X, if_neg Y, if_true]
    split_ifs <;> norm_num
  have ba : D (a-b) ≤ -2 := by
    have z : a-b ≠ 0 := sub_ne_zero.mpr ha.2.2.1
    have X : a-b ≠ -(a+a) := fun e => x₄ (eq_neg_comm.mp e)
    have Y : a-b ≠ -(b+b) := fun e => y₃ (eq_neg_comm.mp e)
    unfold D
    rw [wave_corr]
    simp only [masses, atom, if_neg z, if_neg (Ne.symm x₃), if_neg (Ne.symm y₄),
      if_neg X, if_neg Y, if_true]
    split_ifs <;> norm_num
  change 36 ≤ energy D
  omega

def c3 : R →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 333) _
def c37 : R →+* ZMod 37 := ZMod.castHom (by decide : 37 ∣ 333) _

def w3 (x : ZMod 3) : ℤ := if x=0 then 2 else -1

def w37 (x : ZMod 37) : ℤ :=
  ([1,1,0,-2,-2,0,3,4,1,-3,-5,-3,2,5,4,0,-4,-5,-2,3,5,3,-1,-4,-3,0,2,2,0,-1,-1,0,0,0,0,0,0] : List ℤ).getD x.val 0

set_option maxHeartbeats 6000000 in
theorem probe_values :
    (corr w3 0 = 6 ∧ corr w3 1 = -3 ∧ corr w3 (-1) = -3) ∧
    (corr w37 0 = 248 ∧ corr w37 1 = 144 ∧ corr w37 (-1) = 144 ∧
     corr w37 3 = -226 ∧ corr w37 (-3) = -226) := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem image : ∀ a : R, 3*a ≠ 0 → c3 a ≠ 0 ∨ c37 a ≠ 0 := by decide

def probe {d : ℕ} [NeZero d] (π : R →+* ZMod d) (w : ZMod d → ℤ)
    (m : ℤ) (f : R → ℤ) : Prop :=
  ∀ k : ZMod d, |m * ∑ i, f i * corr w (k * π i)| ≤ 167 * corr w 0

def Both (m : ℤ) (f : R → ℤ) : Prop :=
  probe c3 w3 m f ∧ probe c37 w37 m f

private theorem flip {d : ℕ} [NeZero d] (π : R →+* ZMod d) (w : ZMod d → ℤ)
    {m : ℤ} {f : R → ℤ} (h : probe π w m f) : probe π w m (-f) := by
  intro k
  simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib, mul_neg, abs_neg] using h k

private theorem swapped {a b : R} {m : ℤ} (h : Both m (wave a b)) :
    Both m (wave b a) := by
  rw [show wave b a = -wave a b by
    funext s; simp only [wave, Pi.neg_apply]; ring]
  exact ⟨flip _ _ h.1, flip _ _ h.2⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem test_wave {a b : R} {m : ℤ} (hm : 56 ≤ m) (z : b ≠ 0)
    (h : Both m (wave a b)) : b ≠ 3*a ∧ b ≠ -(3*a) := by
  have reject : (b = 3*a ∨ b = -(3*a)) → False := by
    intro hb
    have ht : 3*a ≠ 0 := by
      intro e
      rcases hb with h|h <;> apply z <;> simp [h,e]
    rcases image a ht with a3 | a37
    · obtain ⟨k,eq⟩ := (show ∀ x : ZMod 3, x ≠ 0 → ∃ t, t*x=1 by decide) _ a3
      have eb : k * c3 b = 0 := by
        rcases hb with h|h <;> simp [h, map_mul, show c3 3=0 by decide]
      have p := h.1 k
      rw [wave_dot a b (fun i => corr w3 (k * c3 i))] at p
      obtain ⟨p₀,p₁,p₂⟩ := probe_values.1
      simp only [map_neg, mul_neg, eq, eb, neg_zero, p₀, p₁, p₂] at p
      have e := (abs_le.mp p).1
      omega
    · obtain ⟨k,eq⟩ := (show ∀ x : ZMod 37, x ≠ 0 → ∃ t, t*x=1 by decide) _ a37
      have ea : k * c37 (3*a) = 3 := by
        rw [map_mul, map_ofNat, mul_left_comm, eq, mul_one]
      have p := h.2 k
      rw [wave_dot a b (fun i => corr w37 (k * c37 i))] at p
      obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := probe_values.2
      rcases hb with e|e <;>
        simp only [e, map_neg, mul_neg, eq, ea, neg_neg, p₀, p₁, p₂, p₃, p₄] at p <;>
        have upper := (abs_le.mp p).2 <;> omega
  exact ⟨fun w => reject (Or.inl w), fun w => reject (Or.inr w)⟩

theorem exact_zero {m : ℤ} (hm : 56 ≤ m) {f : R → ℤ}
    (hf : Shape f) (h : fourth m f) (p : Both m f) : f = 0 := by
  by_contra hn
  obtain ⟨a,b,t,rfl⟩ := support hf hn (small hm hf h)
  obtain ⟨u,v⟩ := test_wave hm t.2.1 p
  obtain ⟨w,z⟩ := test_wave hm t.1 (swapped p)
  have lo := disjoint_energy t u v w z
  unfold fourth at h
  rw [wave_energy t] at h
  have ne : 56^2 ≤ m^2 := by nlinarith
  have mb := mul_le_mul_of_nonneg_right ne
    (show 0 ≤ energy (corr (wave a b)) by omega)
  omega

/-- No multiplier or proper projection is assumed. -/
theorem criterion (a b : R → ℤ) (m : ℤ) (hm : 56 ≤ m) :
    IsPair a b ↔
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧
      (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
      ∃ f : R → ℤ, Shape f ∧ fourth m f ∧ Both m f ∧
        ∀ s, s ≠ 0 → corr a s + corr b s + 2 = 4*m*f s := by
  constructor
  · intro P
    refine ⟨P.1,P.2.1,P.2.2.1,0,?_,?_,?_,?_⟩
    · simp [Shape]
    · simp [fourth, energy, corr]
    · obtain ⟨p₀,_,_⟩ := probe_values.1
      obtain ⟨q₀,_,_,_,_⟩ := probe_values.2
      simp [Both, probe, p₀, q₀]
    · intro s hs; simp [P.2.2.2 s hs]
  · rintro ⟨x,y,z,f,hf,h,p,e⟩
    refine ⟨x,y,z,?_⟩
    intro s hs
    have r := e s hs
    rw [exact_zero hm hf h p] at r
    simp only [Pi.zero_apply,mul_zero] at r
    omega

end Legendre.Lag
