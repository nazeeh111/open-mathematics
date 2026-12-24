import CrossGram

/-! Uniqueness from ordered auto- and cross-correlations for normalized sign pairs. -/
namespace Legendre.Cross
open Finset
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
variable {n p : ℕ} [NeZero n]

def Normal (a : C n → ℤ) := (∀ i, a i=1 ∨ a i= -1) ∧ (∑ i, a i)=1
def pos (a : C n → ℤ) : R n := encode fun i => if a i=1 then 1 else 0
def product (a b : C n → ℤ) (s : C n) := ∑ i, a (i+s)*b i

theorem pos_binary (a : C n → ℤ) : Binary (pos a) := by
  intro i
  by_cases h : a i = 1 <;> simp [pos,h]

theorem sign_value {a : C n → ℤ} (h : Normal a) (i : C n) :
    a i=2*pos a i-1 := by
  rcases h.1 i with e|e <;> simp [e,pos]

theorem pos_mass (hn : n+1=2*p) {a : C n → ℤ} (h : Normal a) :
    pos a * G = (p:R n)*G := by
  have ha := h.2
  have u : ∑ i, a i=∑ i, (2*pos a i-1) := sum_congr rfl (fun i _ => sign_value h i)
  rw [sum_sub_distrib,← mul_sum,ha,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at u
  ext i : 1
  rw [full_mul,coeff_smul,G_apply,mul_one]
  omega

theorem raw_product (a b : C n → ℤ) (s : C n) :
    (encode a * adj (encode b)) s = product a b s := by
  rw [times]
  symm
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ ?_
  intro i
  simp

theorem pos_product (hn : n+1=2*p) {a b : C n → ℤ} (ha : Normal a) (hb : Normal b) :
    encode a * adj (encode b) =
      4*(pos a * adj (pos b))-(2*(p:R n)+1)*G := by
  have s (x : C n → ℤ) (hx : Normal x) : encode x=2*pos x-G := by
    ext i : 1
    rw [encode_apply,coeff_sub,coeff_nmul,G_apply]
    exact sign_value hx i
  have ma := pos_mass hn ha
  have mb := congrArg (adj (n₀:=n) (K:=ℤ)) (pos_mass hn hb)
  simp only [map_mul,adj_G,map_natCast] at mb
  rw [s a ha,s b hb,map_sub,map_mul,map_ofNat,adj_G]
  have e : (n:R n)+1=2*(p:R n) := by simpa using congrArg (fun u : ℕ => (u:R n)) hn
  have e' : (n:R n)=2*(p:R n)-1 := eq_sub_of_add_eq e
  calc
    _ = 4*(pos a*adj (pos b))-2*(pos a*G)-2*(adj (pos b)*G)+(G:R n)*G := by ring
    _ = _ := by rw [ma,mb,gg,e']; ring

theorem prod_equal (hn : n+1=2*p) {a b c d : C n → ℤ}
    (ha : Normal a) (hb : Normal b) (hc : Normal c) (hd : Normal d)
    (h : ∀ s, product a b s=product c d s) :
    pos a*adj (pos b)=pos c*adj (pos d) := by
  have eq : encode a*adj (encode b)=encode c*adj (encode d) := by
    ext i : 1
    rw [raw_product,raw_product,h]
  rw [pos_product hn ha hb,pos_product hn hc hd] at eq
  apply cancel_int (p:=4) (by decide)
  simpa using sub_left_inj.mp eq

theorem power_self (a : C n → ℤ) (s : C n) : product a a s=corr a s := by
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem pos_norm (hn : n+1=2*p) {c d : C n → ℤ}
    (hc : Normal c) (hd : Normal d) (h : ∀ i, i≠0 → corr c i+corr d i= -2) :
    pos c*adj (pos c)+pos d*adj (pos d)=(p:R n)*(1+G) := by
  have atZero (a : C n → ℤ) (ha : Normal a) : corr a 0=(n:ℤ) := by
    calc
      _ = ∑ _ : C n, (1:ℤ) := by
        apply sum_congr rfl
        intro i _
        rcases ha.1 i with e|e <;> simp [e]
      _ = _ := by simp [ZMod.card]
  have e : encode c * adj (encode c)+encode d*adj (encode d) = 4*(p:R n)-2*G := by
    ext i : 1
    rw [coeff_add,raw_product,raw_product,power_self,power_self,coeff_sub,coeff_nmul,
        coeff_scalar,coeff_nmul,G_apply]
    by_cases g : i=0
    · rw [g,atZero _ hc,atZero _ hd,if_pos rfl]
      omega
    · rw [h i g,if_neg g]
      norm_num
  rw [pos_product hn hc hc,pos_product hn hd hd] at e
  apply cancel_int (p:=4) (by decide)
  have e' := congrArg (fun v : R n => v+2*((2*(p:R n)+1)*G)) e
  dsimp only at e'
  norm_num
  convert e' using 1 <;> ring

theorem ordered_uniqueness [Fact (Nat.Prime p)] (hn : n+1=2*p) (odd : (p:ZMod 2)=1)
    {a b c d : C n → ℤ} (ha : Normal a) (hb : Normal b) (hc : Normal c) (hd : Normal d)
    (leg : ∀ i, i≠0 → corr c i+corr d i= -2)
    (a_eq : ∀ s, corr a s=corr c s) (b_eq : ∀ s, corr b s=corr d s)
    (ab_eq : ∀ s, product a b s=product c d s) :
    ∃ j : C n, (∀ i, c i=a (i-j)) ∧ ∀ i, d i=b (i-j) := by
  have aa := prod_equal hn ha ha hc hc (fun i => by rw [power_self,power_self,a_eq])
  have bb := prod_equal hn hb hb hd hd (fun i => by rw [power_self,power_self,b_eq])
  obtain ⟨j,u,v⟩ := indicator_gram hn odd (pos_binary a) (pos_binary b) (pos_binary c)
    (pos_binary d) (pos_mass hn ha) (pos_mass hn hb) (pos_mass hn hc) (pos_mass hn hd)
    (pos_norm hn hc hd leg) aa bb (prod_equal hn ha hb hc hd ab_eq)
  exact ⟨j,fun i => by rw [sign_value hc,sign_value ha,u],
    fun i => by rw [sign_value hd,sign_value hb,v]⟩

theorem ordered_333 {a b c d : C 333 → ℤ} (h : IsPair a b) (f : IsPair c d)
    (a_eq : ∀ s, corr a s=corr c s) (b_eq : ∀ s, corr b s=corr d s)
    (ab_eq : ∀ s, product a b s=product c d s) :
    ∃ j : C 333, (∀ i, c i=a (i-j)) ∧ ∀ i, d i=b (i-j) := by
  letI : Fact (Nat.Prime 167) := ⟨by decide⟩
  exact ordered_uniqueness (p:=167) (by decide) (by decide : (167:ZMod 2)=1)
    ⟨fun i => (h.1 i).1,h.2.1⟩ ⟨fun i => (h.1 i).2,h.2.2.1⟩
    ⟨fun i => (f.1 i).1,f.2.1⟩ ⟨fun i => (f.1 i).2,f.2.2.1⟩ f.2.2.2 a_eq b_eq ab_eq

/-- For two actual pairs the other autocorrelation follows by subtraction. -/
theorem one_auto_333 {a b c d : C 333 → ℤ} (h : IsPair a b) (f : IsPair c d)
    (a_eq : ∀ s, corr a s=corr c s)
    (ab_eq : ∀ s, product a b s=product c d s) :
    ∃ j : C 333, (∀ i, c i=a (i-j)) ∧ ∀ i, d i=b (i-j) := by
  apply ordered_333 h f a_eq _ ab_eq
  intro s
  have eq := (pair_corr h s).trans (pair_corr f s).symm
  rw [a_eq] at eq
  exact add_left_cancel eq
end
end Legendre.Cross
