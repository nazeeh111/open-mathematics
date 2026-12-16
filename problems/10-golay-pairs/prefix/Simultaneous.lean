import Repetition

/-! Two congruences on the same signs constrain a single determinant. -/
namespace PrefixBound
open Polynomial
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section
variable {p q l d e : ℕ} {A B : ℤ[X]}

def Admits (A B : ℤ[X]) (p d : ℕ) : Prop :=
  ∃ (W : (ZMod p)[X]) (a : ZMod p), W.coeff 0=1 ∧ W.natDegree ≤ d ∧
    a*a= -1 ∧ reduceTo p A*reflect d W=C a*(reduceTo p B*W)

theorem divides_prefix [NeZero p] (hp : Odd p) (hl : 0<l)
    (sa : Signs l A) (sb : Signs l B)
    (za : ∀ i, l ≤ i → A.coeff i=0) (zb : ∀ i, l ≤ i → B.coeff i=0)
    (first : A.coeff 0=1) (adm : Admits A B p d) (j : ℕ) :
    ∃ D : ℕ, (paired j (repeats l j * A) (repeats l j * B)).det = 2^j*(D:ℤ) ∧
      0<D ∧ p^(j-d) ∣ D ∧ D ≤ j.factorial := by
  obtain ⟨W,a,w0,size,ha,eq⟩ := adm
  refine from_filter (a:=-a) hp (repeat_signs hl sa za j) (repeat_signs hl sb zb j)
    (first_repeat hl first j) w0 size (by rw [neg_mul_neg,ha]) ?_
  have distribute (F : ℤ[X]) :
      reduceTo p (repeats l j * F)=reduceTo p (repeats l j) * reduceTo p F := by
    simp only [reduceTo,Polynomial.map_mul]
  have unit : (C (-a) : (ZMod p)[X]) * C a = 1 := by
    rw [←map_mul,neg_mul,ha,neg_neg,map_one]
  rw [distribute,distribute,mul_assoc,mul_assoc,eq,
      mul_left_comm (C (-a)) (reduceTo p (repeats l j)),←mul_assoc (C (-a)),unit,one_mul]

theorem simultaneous [NeZero p] [NeZero q]
    (hp : Odd p) (hq : Odd q) (co : p.Coprime q) (hl : 0<l)
    (sa : Signs l A) (sb : Signs l B)
    (za : ∀ i, l ≤ i → A.coeff i=0) (zb : ∀ i, l ≤ i → B.coeff i=0)
    (first : A.coeff 0=1) (u : Admits A B p d) (v : Admits A B q e)
    (j : ℕ) : p^(j-d) * q^(j-e) ≤ j.factorial := by
  obtain ⟨D,det,pos,multiple,bound⟩ := divides_prefix hp hl sa sb za zb first u j
  obtain ⟨T,det',_,multiple',_⟩ := divides_prefix hq hl sa sb za zb first v j
  have eq : D=T := by
    have h := mul_left_cancel₀ (pow_ne_zero j (by decide : (2:ℤ) ≠ 0)) (det.symm.trans det')
    exact_mod_cast h
  rw [←eq] at multiple'
  have rel : Nat.Coprime (p^(j-d)) (q^(j-e)) := (co.pow_left _).pow_right _
  exact (Nat.le_of_dvd pos (rel.mul_dvd_of_dvd_of_dvd multiple multiple')).trans bound

lemma cutoffs {p d : ℕ} (small : d≤16) (cap : ∀ j : ℕ, p^(j-d) ≤ j.factorial) :
    (d≤10 → p<41) ∧ (d≤12 → p<53) ∧ (d≤14 → p<61) ∧ p<73 := by
  have exclude (m h : ℕ) (pos : 1≤m) (hd : d≤h)
      (large : (m-1).factorial < m^(m-1-h)) : p<m := by
    by_contra bad
    have hm : m≤p := by omega
    apply (not_le.mpr large)
    exact le_trans (Nat.pow_le_pow_right pos (Nat.sub_le_sub_left hd (m-1)))
      ((Nat.pow_le_pow_left hm _).trans (cap (m-1)))
  exact ⟨fun h => exclude 41 10 (by decide) h (by decide),
         fun h => exclude 53 12 (by decide) h (by decide),
         fun h => exclude 61 14 (by decide) h (by decide),
         exclude 73 16 (by decide) small (by decide)⟩

theorem joint_85 (hl : 0<l) (sa : Signs l A) (sb : Signs l B)
    (za : ∀ i, l ≤ i → A.coeff i=0) (zb : ∀ i, l ≤ i → B.coeff i=0)
    (first : A.coeff 0=1) (u : Admits A B 5 d) (v : Admits A B 17 e) :
    19≤max d e ∧ (d≤17 → 20≤e) ∧ (e≤17 → 21≤d) ∧ (e≤18 → 20≤d) := by
  have h := simultaneous (p:=5) (q:=17) (by exact ⟨2,rfl⟩) (by exact ⟨8,rfl⟩)
    (by decide) hl sa sb za zb first u v 84
  have exclude (a b : ℕ) (bad : Nat.factorial 84 < 5^(84-a) * 17^(84-b)) :
      ¬ (d≤a ∧ e≤b) := by
    rintro ⟨da,eb⟩
    apply (not_le.mpr bad)
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 1≤5) (by omega : 84-a≤84-d))
      (Nat.pow_le_pow_right (by decide : 1≤17) (by omega : 84-b≤84-e))).trans h
  have h₁ := exclude 18 18 (by decide)
  have h₂ := exclude 17 19 (by decide)
  have h₃ := exclude 20 17 (by decide)
  have h₄ := exclude 19 18 (by decide)
  omega

#print axioms simultaneous
#print axioms cutoffs
#print axioms joint_85
end
end PrefixBound
