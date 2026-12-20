import SignedEquality

/-! A whole family of equivalent real packing questions at positive strict
bar equality. No divisibility of the pallet dimensions is required. -/
namespace PalletLoading.Signed

variable {a b W H Q S K n : ℕ}

private theorem remainder {t : ℕ} (hb : 0<b) (p : W=Q*b+t) (u : t<b) :
    W/b=Q ∧ W%b=t := by
  subst W
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt u,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u]
  exact ⟨rfl,rfl⟩

private theorem identities (hb : 0<b) (s : Strict b W H Q S K) :
    W*H+Q*S*b*b=K+b*(W*S+H*Q) := by
  have w := Nat.div_add_mod W b
  have h := Nat.div_add_mod H b
  have mw := Nat.mod_lt W hb
  have mh := Nat.mod_lt H hb
  rcases s with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩
  · generalize W/b = q at w ⊢
    generalize H/b = u at h ⊢
    generalize W%b = x at w ⊢
    generalize H%b = y at h ⊢
    rw [← w,← h]
    ring
  · have m : b*(W/b+1)=W+(b-W%b) := by rw [mul_add,mul_one]; omega
    have l : b*(H/b+1)=H+(b-H%b) := by rw [mul_add,mul_one]; omega
    linarith only [congrArg (fun z => z*(b*(H/b+1))) m,congrArg (fun z => z*W) l,
      congrArg (fun z => z*(b-W%b)) l,congrArg (fun z => z*H) m]

theorem next_strict (a : ℕ) (hb : 0<b) (s : Strict b W H Q S K) :
    Strict (b+a) (W+a*Q) (H+a*S) Q S K := by
  have w := Nat.div_add_mod W b
  have h := Nat.div_add_mod H b
  have mw := Nat.mod_lt W hb
  have mh := Nat.mod_lt H hb
  have hp : 0<b+a := by omega
  rcases s with ⟨rfl,rfl,rfl,lt⟩|⟨rfl,rfl,rfl,lt⟩
  · have e : W+a*(W/b) = (W/b)*(b+a) + W%b := by
      linarith only [w]
    have f : H+a*(H/b) = (H/b)*(b+a) + H%b := by
      linarith only [h]
    have we := remainder hp e (by omega)
    have hf := remainder hp f (by omega)
    left
    rw [we.2,hf.2]
    exact ⟨we.1.symm,hf.1.symm,rfl,lt.trans_le (Nat.mul_le_mul (by omega) (by omega))⟩
  · have e : W+a*(W/b+1) = (W/b)*(b+a) + (W%b+a) := by linarith only [w]
    have f : H+a*(H/b+1) = (H/b)*(b+a) + (H%b+a) := by linarith only [h]
    have we := remainder hp e (by omega)
    have hf := remainder hp f (by omega)
    right
    rw [we.2,hf.2,we.1,hf.1,Nat.add_sub_add_right,Nat.add_sub_add_right]
    exact ⟨rfl,rfl,rfl,lt.trans_le (Nat.mul_le_mul (by omega) (by omega))⟩

theorem next_area (hb : 0<b) (s : Strict b W H Q S K) (lo : W*H=n*(a*b)+K) :
    (W+a*Q)*(H+a*S)=(n+Q*S)*(a*(b+a))+K := by
  have r : W*S+H*Q=n*a+Q*S*b := by
    apply Nat.eq_of_mul_eq_mul_left hb
    linarith only [identities hb s,lo]
  linarith only [congrArg (fun z => z*a) r,lo]

theorem repeat_step (ha : 0<a) (hb : 0<b)
    (s : Strict b W H Q S K) (lo : W*H=n*(a*b)+K) (k : ℕ) :
    RealPacks W H a b n ↔ RealPacks (W+k*(a*Q)) (H+k*(a*S)) a (b+k*a) (n+k*(Q*S)) := by
  induction k generalizing W H b n with
  | zero => simp
  | succ k ih =>
    have si := next_strict a hb s
    have area := next_area hb s lo
    have chain := (one_step ha hb s si lo area).trans
      (ih (by omega : 0<b+a) si area)
    simpa only [Nat.succ_mul,add_assoc,add_comm,add_left_comm] using chain

theorem repeat_original {A B u v d : ℕ} (hd : 0<d) (du : d ∣ u) (dv : d ∣ v)
    (ha : 0<u/d) (hb : 0<v/d)
    (s : Strict (v/d) (A/d) (B/d) Q S K)
    (area : (A/d)*(B/d)=n*((u/d)*(v/d))+K) (k : ℕ) :
    RealPacks A B u v n ↔ RealPacks (A/d+k*((u/d)*Q)) (B/d+k*((u/d)*S))
      (u/d) (v/d+k*(u/d)) (n+k*(Q*S)) :=
  (normalize_factor hd du dv).trans (repeat_step ha hb s area k)

#print axioms repeat_original
end PalletLoading.Signed
