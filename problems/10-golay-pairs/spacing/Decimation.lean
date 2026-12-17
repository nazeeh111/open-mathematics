import Stride

/-! Decimating both components of a concentrated split. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 7000000
set_option Elab.async false
noncomputable section

variable {m d e : ℕ} {x y : Golay.Row} {G : Data d e} {u s : ℤ}

lemma even_descent (hm : 1<m) (hx : Golay.binary (2*m) x) (hy : Golay.binary (2*m) y)
    (hc : Golay.complementary (2*m) x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints (2*m) x y u G) (c : concentrated 2 s G.a G.b) :
    ∃ a b, Golay.binary m a ∧ Golay.binary m b ∧ Golay.complementary m a b := by
  obtain ⟨j,p,q⟩:=c
  have hn : 1<2*m:=by omega
  by_cases k : (2:ℤ) ∣ s
  · obtain ⟨a,b⟩:=identify hn hx hy hc hu rhs
    obtain ⟨tx,ax⟩:=part_info (2*m) x y u hx
    obtain ⟨ty,byy⟩:=part_info (2*m) x y u hy
    rw [←a] at tx ax
    rw [←b] at ty byy
    have same : G.U.support=G.V.support:=ax.trans byy.symm
    have co : oneClass 2 j G.U := by
      intro i hi
      have t:=of_class p q (Finsupp.mem_support_iff.mp hi)
      omega
    have fo : oneClass 2 j G.V := by
      intro i hi
      exact co i (by rw [same];exact hi)
    have all (i : ℤ) (l : i∈sites (2*m)) (a : 2∣i-j) : i∈G.U.support := by
      obtain ⟨hi,h⟩:=mem_sites.mp l
      have atNat:=mirror hn hx hy hc hu rhs (i:=i.toNat) (by omega)
      rw [Int.toNat_of_nonneg hi] at atNat
      apply Finsupp.mem_support_iff.mpr
      apply atNat.mpr
      by_contra non
      have t:=co _ (Finsupp.mem_support_iff.mpr non)
      omega
    have su : stride m G.U (j%2) := by
      refine stride_of_sign ?_ co ?_
      swap
      · intro i hi ha
        have nz:=Finsupp.mem_support_iff.mp (all i hi ha)
        have :=tx i
        omega
      · rw [ax];exact filter_subset _ _
    have sv : stride m G.V (j%2) := by
      refine stride_of_sign ?_ fo ?_
      swap
      · intro i hi ha
        have m:=all i hi ha
        rw [same] at m
        have nz:=Finsupp.mem_support_iff.mp m
        have :=ty i
        omega
      · rw [byy];exact filter_subset _ _
    apply smaller su sv
    rw [a,b]
    exact (part_gram hn hx hy hc hu).1
  · have ht:=axial (by omega) hy rhs
    have cl : oneClass 2 j G.C := by
      intro i hi
      have n:=Finsupp.mem_support_iff.mp hi
      change G.a i+(rev G.b*G.t) i≠0 at n
      rw [ht,reflected] at n
      by_contra no
      have ra : G.a i=0 := by
        by_contra n
        exact no (p i (Finsupp.mem_support_iff.mpr n))
      have rb : G.b ((↑(2*m:ℕ):ℤ)-1-i)=0 := by
        by_contra n
        have :=q _ (Finsupp.mem_support_iff.mpr n)
        omega
      rw [ra,rb,mul_zero,add_zero] at n
      contradiction
    have el : oneClass 2 (s+j) G.E := by
      intro i hi
      have n:=Finsupp.mem_support_iff.mp hi
      change G.b i-(rev G.a*G.t) i≠0 at n
      rw [ht,reflected] at n
      by_contra no
      have rb : G.b i=0 := by
        by_contra n
        exact no (q i (Finsupp.mem_support_iff.mpr n))
      have ra : G.a ((↑(2*m:ℕ):ℤ)-1-i)=0 := by
        by_contra n
        have :=p _ (Finsupp.mem_support_iff.mpr n)
        omega
      rw [ra,rb,mul_zero,sub_zero] at n
      contradiction
    have eq (i : ℤ) : G.C i + G.E i=word (2*m) x i :=
      congrArg (fun a:R=>a i) rhs.first
    have ins (i : ℤ) (off : i∉sites (2*m)) : G.C i=0 ∧ G.E i=0 := by
      have a:=eq i
      have b : G.C i-G.E i=word (2*m) y i := congrArg (fun p:R=>p i) rhs.second
      rw [word_at,if_neg off] at a b
      omega
    have sc : stride m G.C (j%2) := by
      refine stride_of_sign ?_ cl ?_
      swap
      · intro i hi a
        have t:=eq i
        rw [word_at,if_pos hi] at t
        have ze : G.E i=0 := by
          by_contra bad
          have :=el _ (Finsupp.mem_support_iff.mpr bad)
          omega
        have :=mem_sites.mp hi
        have l:=hx i.toNat (by omega)
        omega
      · intro i h
        by_contra bad
        exact Finsupp.mem_support_iff.mp h (ins i bad).1
    have se : stride m G.E ((s+j)%2) := by
      refine stride_of_sign ?_ el ?_
      swap
      · intro i hi a
        have t:=eq i
        rw [word_at,if_pos hi] at t
        have zc : G.C i=0 := by
          by_contra bad
          have :=cl _ (Finsupp.mem_support_iff.mpr bad)
          omega
        have :=mem_sites.mp hi
        have l:=hx i.toNat (by omega)
        omega
      · intro i h
        by_contra bad
        exact Finsupp.mem_support_iff.mp h (ins i bad).2
    apply smaller sc se
    have n:=gram_word hx hy hc
    rw [←rhs.first,←rhs.second] at n
    apply scalar_cancel (n:=2) (by decide)
    rw [←Nat.cast_mul,←n,Nat.cast_ofNat]
    simp only [gram,map_add,map_sub];ring

theorem odd_case (hm : 1<m) (odd : m%2=1)
    (hx : Golay.binary (2*m) x) (hy : Golay.binary (2*m) y)
    (hc : Golay.complementary (2*m) x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints (2*m) x y u G) (c : concentrated 2 s G.a G.b) : False := by
  obtain ⟨a,b,p,q,r⟩:=even_descent hm hx hy hc hu rhs c
  have t:=Golay.mirror_agreement m hm a b p q r (m/2) (by omega)
  rw [show m-1-m/2=m/2 by omega] at t
  omega

#print axioms even_descent
#print axioms odd_case
end
end GolaySpacing
