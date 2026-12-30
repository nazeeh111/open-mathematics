import Std

/-! Construct arbitrarily many coprime factorizations of one odd integer
    without assuming the infinitude of primes or using a factorization oracle.
    The lengths after the common 1 are sorted before testing distinctness. -/
namespace Strips

def Factors (m d : Nat) := ∃ e : Nat, m=d*e ∧ d.gcd e=1

theorem enough (k : Nat) : ∃ m : Nat, ∃ l : List Nat,
    m>1 ∧ m%2=1 ∧ l.length=k ∧ l.Nodup ∧ ∀ d∈l, Factors m d := by
  induction k with
  | zero => exact ⟨3,[],by decide,by decide,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨m,l,hm,ho,hh,nd,f⟩ := ih
    let t := 2*m+1
    have pos : t>m := by unfold t; omega
    have cp : t.gcd m=1 := by simp [t]
    refine ⟨m*t,t::l,?_,?_,by simp [hh],?_,?_⟩
    · have := Nat.le_mul_of_pos_right m (show 0<t by omega)
      omega
    · rw [Nat.mul_mod,ho,show t%2=1 by unfold t; omega]
    · apply List.nodup_cons.mpr
      refine ⟨fun mem => ?_,nd⟩
      obtain ⟨e,h,_⟩ := f t mem
      have := Nat.le_of_dvd (show 0<m by omega) (show t ∣ m from ⟨e,h⟩)
      omega
    · intro d mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨m,Nat.mul_comm _ _,cp⟩
      · obtain ⟨e,h,g⟩ := f d mem
        have dt : d.gcd t=1 := by
          unfold t
          rw [h,← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
          simp
        exact ⟨e*t,by rw [h,Nat.mul_assoc],
          (Nat.gcd_mul_right_right_of_gcd_eq_one g).trans dt⟩

def dims (d e : Nat) :=
  (min (3*d-1) (2*e-1), max (3*d-1) (2*e-1))

theorem odd_index {m d e : Nat} (h : m=d*e) (o : m%2=1) : d%2=1 := by
  rw [h,Nat.mul_mod] at o
  by_cases z : d%2=0
  · rw [z,Nat.zero_mul] at o
    contradiction
  omega

theorem sorted_injective {d e f g : Nat} (od : d%2=1) (of' : f%2=1)
    (he : 0<e) (hg : 0<g) (eq : dims d e=dims f g) : d=f := by
  simp only [dims,Prod.mk.injEq] at eq
  omega

theorem many_sizes (k : Nat) : ∃ m : Nat, ∃ sizes : List (Nat × Nat),
    m>1 ∧ m%2=1 ∧ sizes.length=k ∧ sizes.Nodup ∧
    ∀ p∈sizes, ∃ d e, p=dims d e ∧ m=d*e ∧ d.gcd e=1 := by
  obtain ⟨m,l,hm,odd,len,nd,f⟩ := enough k
  have pos (d : Nat) (hd : d∈l) : 0<m/d ∧ m=d*(m/d) ∧ d.gcd (m/d) = 1 := by
    obtain ⟨e,h,g⟩ := f d hd
    have p := odd_index h odd
    have dp : 0<d := by omega
    have ep : 0<e := by
      cases e with
      | zero => simp at h; omega
      | succ t => omega
    have r : m/d=e := by rw [h,Nat.mul_div_cancel_left _ dp]
    rw [r]
    exact ⟨ep,h,g⟩
  refine ⟨m,l.map (fun d => dims d (m/d)),hm,odd,by simp [len],?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne same
    obtain ⟨x,y,_⟩ := pos _ ha
    obtain ⟨u,v,_⟩ := pos _ hb
    exact ne (sorted_injective (odd_index y odd) (odd_index v odd) x u same)
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    exact ⟨d,m/d,rfl,(pos _ hd).2⟩

#print axioms many_sizes
end Strips
