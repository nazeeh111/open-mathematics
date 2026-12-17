import GridCertificate
import ThreeProjection
import Mathlib.Algebra.BigOperators.Fin

/-! Exact optima on the two infinite sequences of squares just below
five long tile lengths. The lower bounds use lists of grid boxes. -/
namespace PalletLoading.Samples
open Lines Grids

variable {n W H b a : ℕ}

def Weight (p : Box) := p.w*p.h

theorem list_cert (L : List Box)
    (aligned : ∀ p ∈ L, Aligned a b p)
    (inside : ∀ p ∈ L, Within W H p) (sep : L.Pairwise Apart) :
    Cert W H a b L.length (L.map Weight).sum := by
  refine ⟨Fin L.length,inferInstance,L.get,?_,?_,?_,?_,?_⟩
  · exact (Fintype.card_fin _).le
  · exact fun i => aligned _ (L.get_mem i)
  · exact fun i => inside _ (L.get_mem i)
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact List.pairwise_iff_get.mp sep i j h
    · have e := List.pairwise_iff_get.mp sep j i h
      unfold Apart at *
      omega
  · apply le_of_eq
    exact (Fin.sum_univ_fun_getElem L Weight).symm

theorem restrict (p : RealPacks W H a b n) {m : ℕ} (h : m≤n) :
    RealPacks W H a b m := by
  obtain ⟨w,t,d,x,y,xs,pair⟩ := p
  let f := Fin.castLE h
  refine ⟨w ∘ f,t ∘ f,fun i => d (f i),x ∘ f,y ∘ f,fun i => xs (f i),?_⟩
  exact fun i j ne => pair (f i) (f j) (fun e => ne (Fin.castLE_injective h e))

def Hor (b x y c r : ℕ) : Box := ⟨x,y,b*c,3*r⟩
def Ver (b x y c r : ℕ) : Box := ⟨x,y,3*c,b*r⟩

theorem alignH (b x y c r : ℕ) : Aligned 3 b (Hor b x y c r) :=
  .inr ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem alignV (b x y c r : ℕ) : Aligned 3 b (Ver b x y c r) :=
  .inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

def oneList (d : ℕ) : List Box :=
  let b := 3*d+10
  let D := d+3
  [Hor b 0 0 2 (2*D+1),
   Ver b (2*b) 1 (3*D) 2,
   Ver b 0 (2*b+1) (3*D) 1,
   Hor b (9*D) (2*b+1) 2 (d+2),
   Ver b 0 (3*b+1) (2*D) 1,
   Hor b (6*D) (3*b+1) 1 (d+2),
   Ver b (9*D+2) (3*b-3) (2*D) 1,
   Hor b 0 (4*b+1) 2 (d+2),
   Ver b (6*D+2) (4*b-3) (3*D) 1]

def twoList (d : ℕ) : List Box :=
  let b := 3*d+11
  let D := d+3
  [Hor b 0 0 2 (2*D),
   Ver b (2*b) 0 (b-1) 2,
   Hor b (2*b-3) (2*b) 3 (b-1),
   Ver b 0 (2*b-3) (2*D) 3]

set_option maxHeartbeats 800000 in
theorem one_grid (d : ℕ) :
    Cert (15*d+47) (15*d+47) 3 (3*d+10) 9 ((25*d+72)*(3*(3*d+10))) := by
  have ca : ∀ p ∈ oneList d, Aligned 3 (3*d+10) p := by
    simp [oneList,alignH,alignV]
  have cf : ∀ p ∈ oneList d, Within (15*d+47) (15*d+47) p := by
    simp [oneList,Within,Hor,Ver]
    all_goals omega
  have cs : (oneList d).Pairwise Apart := by
    simp [oneList,List.pairwise_cons,Apart,Hor,Ver]
    all_goals omega
  have area : ((oneList d).map Weight).sum = (25*d+72)*(3*(3*d+10)) := by
    simp [oneList,Weight,Hor,Ver]
    ring
  rw [← area]
  exact list_cert _ ca cf cs

theorem two_grid (d : ℕ) :
    Cert (15*d+52) (15*d+52) 3 (3*d+11) 4 ((25*d+80)*(3*(3*d+11))) := by
  have ca : ∀ p ∈ twoList d, Aligned 3 (3*d+11) p := by
    simp [twoList,alignH,alignV]
  have cf : ∀ p ∈ twoList d, Within (15*d+52) (15*d+52) p := by
    simp [twoList,Within,Hor,Ver]
    all_goals omega
  have cs : (twoList d).Pairwise Apart := by
    simp [twoList,List.pairwise_cons,Apart,Hor,Ver]
    all_goals omega
  have area : ((twoList d).map Weight).sum = (25*d+80)*(3*(3*d+11)) := by
    simp [twoList,Weight,Hor,Ver,show 3*d+11-1=3*d+10 by omega]
    ring
  rw [← area]
  exact list_cert _ ca cf cs

private theorem remainder (h : 3<b) :
    (5*b-3)/b=4 ∧ (5*b-3)%b=b-3 := by
  have e : 5*b-3=(b-3)+b*4 := by omega
  have lt : b-3<b := by omega
  rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,rfl⟩

theorem one_exact (d n : ℕ) :
    RealPacks (15*d+47) (15*d+47) 3 (3*d+10) n ↔ n≤25*d+72 := by
  constructor
  · intro p
    by_contra! large
    have q := restrict p (show 25*d+73 ≤ n by omega)
    have h := remainder (show 3<3*d+10 by omega)
    rw [show 5*(3*d+10)-3=15*d+47 by omega] at h
    have area : (15*d+47)*(15*d+47)=(25*d+73)*(3*(3*d+10))+(3*d+19) := by ring
    have lt : 3*d+19 < (15*d+47)%(3*d+10)*((15*d+47)%(3*d+10)) := by
      rw [h.2,show 3*d+10-3=3*d+7 by omega,
          show (3*d+7)*(3*d+7) = 9*d*d+42*d+49 by ring]
      omega
    have z := four_four q (by omega) h.1 h.1 (by omega) (by omega) area lt
    omega
  · intro h
    exact restrict ((one_grid d).sound (by decide) (by omega)) h

theorem two_exact (d n : ℕ) :
    RealPacks (15*d+52) (15*d+52) 3 (3*d+11) n ↔ n≤25*d+80 := by
  constructor
  · intro p
    by_contra! large
    have q := restrict p (show 25*d+81 ≤ n by omega)
    have h := remainder (show 3<3*d+11 by omega)
    rw [show 5*(3*d+11)-3=15*d+52 by omega] at h
    have area : (15*d+52)*(15*d+52)=(25*d+81)*(3*(3*d+11))+(6*d+31) := by ring
    have lt : 6*d+31 < (15*d+52)%(3*d+11)*((15*d+52)%(3*d+11)) := by
      rw [h.2,show 3*d+11-3=3*d+8 by omega,
          show (3*d+8)*(3*d+8) = 9*d*d+48*d+64 by ring]
      omega
    have z := four_four q (by omega) h.1 h.1 (by omega) (by omega) area lt
    omega
  · intro h
    exact restrict ((two_grid d).sound (by decide) (by omega)) h

theorem square_62 (n : ℕ) : RealPacks 62 62 3 13 n ↔ n≤97 :=
  one_exact 1 n

#print axioms one_exact
#print axioms two_exact
#print axioms square_62
end PalletLoading.Samples
