import Alternative

namespace IntervalAvoidance.Relay
open StateAvoidance

def build (p : Nat) (hp : 2≤p) : Layout :=
  let m := 4*p*p
  let B := 4*m-4*p
  let D := 2*B+p
  have hm : 8*p ≤ m := by
    have := Nat.mul_le_mul_left (4*p) hp
    unfold m
    omega
  ⟨p,m,B,D,1,1+2*D,hp,rfl,by unfold B; omega,rfl,Nat.le_refl _,rfl⟩

theorem forms (u : Layout) (hu : u.L=1) :
    u.m = 4*u.p^2 ∧ u.B+4*u.p=16*u.p^2 ∧ u.D+7*u.p=32*u.p^2 ∧
    u.n+14*u.p=64*u.p^2+1 ∧ low u+3*u.p=12*u.p^2 ∧
    u.fee+4*u.p=8*u.p^2 := by
  have m : u.m=4*u.p^2 := by rw [u.hm,Nat.mul_assoc,Nat.pow_two]
  have := u.hb
  have := u.hd
  have := u.hn
  have := u.mass
  unfold low Layout.fee
  omega

variable (t s : Layout)

structure Sizes : Prop where
  first : s.L=1
  second : t.L=1
  size : 12 ≤ s.p
  ratio : t.p+1=11*s.p

namespace Sizes
variable {t s} (Z : Sizes t s)

include Z

theorem eq : t.p^2+22*s.p = 121*s.p^2+1 := by
  have h := congrArg (fun x : Nat => x^2) Z.ratio
  dsimp only at h
  rw [Nat.mul_pow] at h
  have t2 : (t.p+1)^2=t.p^2+2*t.p+1 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  rw [t2] at h
  have := Z.ratio
  omega

theorem large : 12*s.p ≤ s.p^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ Z.size

theorem gap : s.B+1 < low t := by
  have := Z.eq
  have := Z.large
  have := Z.ratio
  have := Z.size
  have := forms t Z.second
  have := forms s Z.first
  omega

theorem residue : (low t)%s.D=12*s.p^2+18*s.p+15 := by
  have := Z.eq
  have := Z.large
  have := Z.ratio
  have := Z.size
  have := forms t Z.second
  have := forms s Z.first
  have h : low t = 12*s.p^2+18*s.p+15+45*s.D := by omega
  rw [h,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : 12*s.p^2+18*s.p+15<s.D)]

theorem active : s.active ((low t)%s.D) := by
  have := Z.large
  have := Z.size
  have := forms s Z.first
  unfold Layout.active
  rw [Z.residue]
  omega

theorem short : (suffix t).length ≤ s.n+t.n := by
  have := endpoints t
  have := t.hn
  have := Z.second
  have := t.period
  simp only [suffix,block,clock,List.length_cons,List.length_append,List.length_replicate,
    List.length_nil]
  omega

theorem scale : s.n+t.n ≤ 8000*s.p^2 ∧ s.n+t.n ≤ 9*t.fee := by
  have := Z.eq
  have := Z.large
  have := Z.ratio
  have := Z.size
  have := forms t Z.second
  have := forms s Z.first
  omega

theorem price : s.p*(s.n+t.n) ≤ (t.p-s.p)*t.fee := by
  have b := Nat.mul_le_mul_left s.p Z.scale.2
  rw [← Nat.mul_assoc] at b
  have := Z.size
  have := Z.ratio
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (by omega))

theorem conclusion :
    StronglyConnected (step t s) ∧ Synchronizing (step t s) ∧
    (suffix t).length ≤ s.n+t.n ∧
    (mixed t s).Nodup ∧ (mixed t s).length=s.p+1 ∧
    (∀ x, R t s x → (x ∈ mixed t s ↔ run (step t s) x (suffix t) = .inl (s.C 0))) ∧
    (∀ vs, Channel.Descent (step t s) (R t s) (mixed t s) vs →
        ∃ u ∈ vs, s.p*(s.n+t.n) ≤ List.length u) ∧
    (∀ w, Avoids (step t s) (.inl (s.C 0)) w → s.p*s.fee ≤ w.length) ∧
    Avoids (step t s) (.inl (s.C 0)) s.witness ∧
    Channel.Descent (step t s) (R t s) (thinList t s 0)
      (List.replicate s.p (block (2*s.m))) := by
  refine ⟨connected t s Z.second Z.first Z.gap,sync t s Z.second Z.first Z.gap,
    Z.short,mixed_clean t s Z.active,mixed_size t s,
    mixed_correct t s Z.second Z.first Z.active,?_,(patch0 t s Z.first).lower,
    short_avoider t s Z.second Z.first Z.gap,good_suffix t s Z.second Z.first Z.gap⟩
  intro vs h
  obtain ⟨u,m,l⟩ := fixed_suffix t s Z.second Z.first Z.active h
  exact ⟨u,m,Nat.le_trans Z.price l⟩

end Sizes

theorem family (k : Nat) (h : 12 ≤ k) :
    ∃ t s, Sizes t s ∧ s.p=k := by
  refine ⟨build (11*k-1) (by omega),build k (by omega),
    ⟨rfl,rfl,h,?_⟩,rfl⟩
  change 11*k-1+1=11*k
  omega

end IntervalAvoidance.Relay

#print axioms IntervalAvoidance.Relay.Sizes.scale
#print axioms IntervalAvoidance.Relay.Sizes.conclusion
#print axioms IntervalAvoidance.Relay.family
