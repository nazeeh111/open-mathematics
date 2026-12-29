import ProfileExact

/-! Write u_i for the total number of bands on strip i, including
the q complete layers. When R=mP+1 the number of available vertical
slots is m times their sum, plus q. The horizontal room is a sum of
independent floors. Unused slots impose no extra constraints. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l q N : ℕ}

private theorem adjust {ι : Type} (S : Finset ι) (u : ι → ℕ)
    (room : ∀ i ∈ S, q≤u i) (lo : S.card*q≤N) (hi : N≤∑ i ∈ S, u i) :
    ∃ v : ι → ℕ, (∀ i ∈ S, q≤v i ∧ v i≤u i) ∧ (∑ i ∈ S, v i)=N := by
  classical
  induction S using Finset.induction_on generalizing N with
  | empty =>
    simp only [sum_empty] at hi
    exact ⟨u,by simp,by simp [Nat.eq_zero_of_le_zero hi]⟩
  | @insert i S ne ih =>
    let r := min (u i) (N-S.card*q)
    have cap := room i (mem_insert_self _ _)
    rw [card_insert_of_not_mem ne,add_mul,one_mul] at lo
    rw [sum_insert ne] at hi
    have slot : q≤r ∧ r≤u i ∧ r≤N := by unfold r; omega
    have left : S.card*q≤N-r := by unfold r; omega
    have needed : S.card*q≤∑ j ∈ S, u j := by
      have a : ∑ _j ∈ S, q ≤ ∑ j ∈ S, u j := sum_le_sum (fun _ hj => room _ (mem_insert_of_mem hj))
      rwa [sum_const,smul_eq_mul] at a
    have right : N-r≤∑ j ∈ S, u j := by
      unfold r
      rcases le_total (u i) (N-S.card*q) with h|h
      · rw [min_eq_left h]
        omega
      · rw [min_eq_right h]
        omega
    obtain ⟨v,h,total⟩ := ih (fun j hj => room j (mem_insert_of_mem hj)) left right
    let f (j : ι) := if j=i then r else v j
    have old (j) (hj : j ∈ S) : f j=v j := if_neg (fun e : j=i => ne (e ▸ hj))
    refine ⟨f,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with e|e
      · subst j
        simpa [f] using And.intro slot.1 slot.2.1
      · rw [old j e]
        exact h j e
    · rw [sum_insert ne,sum_congr rfl old,total,show f i=r from if_pos rfl]
      exact Nat.add_sub_of_le slot.2.2

theorem allocate (u : Fin P → ℕ) (room : ∀ i, q≤u i)
    (lo : P*q≤N) (hi : N≤∑ i, u i) :
    ∃ v : Fin P → ℕ, (∀ i, q≤v i ∧ v i≤u i) ∧ (∑ i, v i)=N := by
  obtain ⟨v,a,e⟩ := adjust univ u (q:=q) (N:=N) (fun i _ => room i) (by simpa using lo) hi
  exact ⟨v,fun i => a i (mem_univ _),e⟩

def spare (H a b x : ℕ) := (H-x*b)/a

def Supply (H a b P m k l q : ℕ) : Prop :=
  ∃ u : Fin P → ℕ, (∀ i, q≤u i ∧ u i≤H/b) ∧
    l≤m*(∑ i, u i)+q ∧ k≤∑ i, spare H a b (u i)

private theorem slots (mode : R=m*P+1 ∨ q=0) (u : Fin P → ℕ) :
    q*R+m*(∑ i, u i)=m*(∑ i, (q+u i))+q := by
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  rcases mode with e|e <;> rw [e] <;> ring

theorem Layers.supply (f : Layers H a b P R m k l q)
    (ha : 0<a) (hb : 0<b) (mode : R=m*P+1 ∨ q=0) : Supply H a b P m k l q := by
  obtain ⟨room,_,u,v,fit,tot,enough,_⟩ := f
  refine ⟨fun i => q+u i,?_,enough.trans_eq (slots mode u),?_⟩
  · intro i
    refine ⟨Nat.le_add_right _ _,(Nat.le_div_iff_mul_le hb).mpr ?_⟩
    rw [add_mul]
    have := fit i
    omega
  · rw [← tot]
    refine sum_le_sum fun i _ => ?_
    unfold spare
    rw [Nat.le_div_iff_mul_le ha,add_mul]
    have := fit i
    omega

theorem Triangle.of_supply (d : Triangle W a b P R m) (mode : R=m*P+1 ∨ q=0)
    (s : Supply H a b P m k l q) : RealSplit W H a b k l := by
  obtain ⟨u,bounds,lo,hi⟩ := s
  obtain ⟨v,bv,sum⟩ := allocate (q:=0) (fun i => spare H a b (u i))
    (fun _ => Nat.zero_le _) (by simp) hi
  have room : q*b≤H := by
    have t := bounds ⟨0,d.hp⟩
    exact (Nat.le_div_iff_mul_le d.hb).mp (t.1.trans t.2)
  let r (i) := u i-q
  have e (i) : u i=q+r i := (Nat.add_sub_of_le (bounds i).1).symm
  refine d.realize_many room r v ?_ sum ?_
  · intro i
    have val := (Nat.le_div_iff_mul_le d.ha).mp (bv i).2
    have cap := (Nat.le_div_iff_mul_le d.hb).mp (bounds i).2
    rw [e i,add_mul] at val cap
    omega
  · rw [slots mode r,show (∑ i, (q+r i))=∑ i, u i from sum_congr rfl (fun i _ => (e i).symm)]
    exact lo

/-- A proportional width requires no complete layers. -/
theorem Triangle.proportional (d : Triangle W a b P R m) (base : R=m*P) :
    RealSplit W H a b k l ↔ Supply H a b P m k l 0 := by
  constructor
  · intro p
    obtain ⟨q,f,h⟩ := d.necessary p
    have := f base
    subst q
    exact h.supply d.ha d.hb (Or.inr rfl)
  · exact d.of_supply (Or.inr rfl)

theorem Triangle.plus_one (d : Triangle W a b P R m) (base : R=m*P+1) :
    RealSplit W H a b k l ↔ ∃ q≤l/R, Supply H a b P m k l q := by
  constructor
  · intro p
    obtain ⟨q,_,h⟩ := d.necessary p
    exact ⟨q,(Nat.le_div_iff_mul_le (by omega : 0<R)).mpr h.2.1,
      h.supply d.ha d.hb (Or.inl base)⟩
  · exact fun ⟨_,_,s⟩ => d.of_supply (Or.inl base) s

#print axioms allocate
#print axioms Layers.supply
#print axioms Triangle.of_supply
#print axioms Triangle.proportional
#print axioms Triangle.plus_one
end PalletLoading.Support.Sampling.Profile
