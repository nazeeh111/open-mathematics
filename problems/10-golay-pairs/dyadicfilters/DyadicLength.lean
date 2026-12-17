import Encode

/-! For a binary complementary pair whose normalized parameters
are dyadic, no prime other than 2 or 5 can divide its length. -/
namespace DyadicGolay
open GolayDivision RationalGolay Piece
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false

private def sign0 (x : ℚ) := x= -1 ∨ x=0 ∨ x=1
private def scaled (d : ℕ) (x : ℤ) := x= -(2^d) ∨ x=0 ∨ x=2^d

private lemma both {x y : SignRow} {n : ℕ} (t : pair (n+1) x y) (i : ℕ) :
    sign0 (split (n+1) x y i).1 ∧ sign0 (split (n+1) x y i).2 := by
  have z:=Nat.succ_pos n
  by_cases h : i<n+1
  · rcases t.1 0 z with a|a <;> rcases t.2.1 0 z with b|b <;>
    rcases t.1 i h with c|c <;> rcases t.2.1 i h with d|d <;>
      norm_num [sign0,split,normalize,h,z,a,b,c,d]
  · simp [sign0,split,normalize,h]

private lemma transfer {d : ℕ} {x : ℤ} {q : ℚ}
    (h : (x:ℚ)=2^d*q) (t : sign0 q) : scaled d x := by
  rcases t with rfl|rfl|rfl
  · left; rw [mul_neg_one] at h;exact_mod_cast h
  · right;left;rw [mul_zero] at h;exact_mod_cast h
  · right;right;rw [mul_one] at h;exact_mod_cast h

private lemma coefs {P : Piece} {n d : ℕ} {x y : SignRow}
    (e : Fits P d n (split (n+1) x y)) (t : pair (n+1) x y) (j : ℤ) :
    scaled d (P.a j) ∧ scaled d (P.b j) := by
  by_cases h : ∃ i, j=loc n i
  · obtain ⟨i,rfl⟩:=h
    exact ⟨transfer (e.left i) (both t i).1,transfer (e.right i) (both t i).2⟩
  · push_neg at h
    obtain ⟨a,b⟩:=e.outside j h
    exact ⟨Or.inr (Or.inl a),Or.inr (Or.inl b)⟩

private lemma even_row {d : ℕ} {f : R} (eq : ∀ i, scaled (d+1) (f i)) :
    red f=0 := by
  rw [red_dvd,show (2:R)=(↑(2:ℕ):R) from rfl,dvd_iff]
  intro i
  have t:=eq i
  unfold scaled at t
  rw [pow_succ] at t
  omega

private lemma reduce_row {d : ℕ} {f g : R} (e : f=2*g)
    (i : ℤ) (h : scaled (d+1) (f i)) : scaled d (g i) := by
  unfold scaled at *
  have q : f i=2*g i := by rw [e];exact scalar 2 g i
  rw [pow_succ] at h
  omega

lemma four {P Q : Piece} (e : twice P Q) : P.wt=4*Q.wt := by
  have a:=P.norm
  rw [e.1,e.2,map_mul,map_mul,map_ofNat] at a
  have h : (P.wt:R)=4*Q.wt := by rw [←a,←Q.norm]; ring
  have t:=congrArg (fun v : R => v 0) h
  change (P.wt:R) 0=((↑(4:ℕ):R)*(Q.wt:R)) 0 at t
  have z (n : ℕ) : (n:R) 0=(n:ℤ) := by
    rw [AddMonoidAlgebra.natCast_def]
    exact Finsupp.single_eq_same
  rw [scalar,z,z] at t
  omega

private lemma finish {P : Piece} (d n : ℕ) (w : Word P)
    (sz : (P.wt:ℚ)=((2:ℚ)^d)^2*n)
    (v : ∀ i, scaled d (P.a i) ∧ scaled d (P.b i)) : shape n := by
  induction d generalizing P with
  | zero =>
    simp only [pow_zero,one_pow,one_mul] at sz
    have eq : P.wt=n := by exact_mod_cast sz
    rw [←eq]
    apply integral w
    constructor
    · intro i; simpa only [scaled,pow_zero] using (v i).1
    · intro i; simpa only [scaled,pow_zero] using (v i).2
  | succ d ih =>
    have t : divisible P :=
      ⟨even_row (fun i => (v i).1),even_row (fun i => (v i).2)⟩
    obtain ⟨Q,g,h⟩:=contraction w t
    apply ih g
    · rw [four h,Nat.cast_mul,Nat.cast_ofNat,pow_succ _ d] at sz
      linarith
    · exact fun i => ⟨reduce_row h.1 i (v i).1,reduce_row h.2 i (v i).2⟩

/-- The input hypotheses are the two sign conditions, ordinary positive
lag cancellation and dyadicity of the unique normalized parameter list.
No enumeration or extra number-theoretic hypothesis is used. -/
theorem length {n : ℕ} {x y : SignRow} (t : pair (n+1) x y)
    {L : List ℚ} (len : L.length=n) (eq : run L=split (n+1) x y)
    (dy : ∀ a∈L, dyadic a) : shape (n+1) := by
  obtain ⟨K,⟨k,u,r⟩,_⟩:=binary_chain t
  have same : K=L :=run_unique (k.trans len.symm) (u.trans eq.symm)
  rw [same] at r
  obtain ⟨P,d,w,e,h⟩:=encode L dy
  rw [len,eq] at e
  rw [r] at h
  exact finish d (n+1) w h (coefs e t)

theorem forbidden {n p : ℕ} (pr : p.Prime) (odd : ¬p ∣ 2) (other : ¬p ∣ 5)
    (div : p ∣ n) : ¬shape n := by
  rintro ⟨a,b,rfl⟩
  rcases pr.dvd_mul.mp div with d|d
  · exact odd (pr.dvd_of_dvd_pow d)
  · exact other (pr.dvd_of_dvd_pow d)

theorem no170 {x y : SignRow} (t : pair 170 x y)
    {L : List ℚ} (len : L.length=169) (eq : run L=split 170 x y) :
    ¬(∀ a∈L, dyadic a) := by
  intro h
  exact forbidden (p:=17) (by decide) (by decide) (by decide) (by decide : 17 ∣ 170)
    (length (n:=169) t len eq h)

#print axioms length
#print axioms forbidden
#print axioms no170
end
end DyadicGolay
