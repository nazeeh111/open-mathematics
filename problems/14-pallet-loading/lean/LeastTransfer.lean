import LeastLift
import ChainTree
import MarkedComplete

/-! Existing certificate languages on the chosen representatives.
The marked reader is complete with a numerical bound in least waste.
Its finite search may take exponential time. The recursive chain
reader is complete for finite trees, with no length bound assumed. -/

namespace PalletLoading.Least
open Marked.Serial

variable {A B u v n F : ℕ} {I J : Instance}

def restricted (I : Instance) (n : ℕ) := max 1 (waste I n).toNat

theorem parameter_eq (cp : I.sides.x.Coprime I.sides.y) (n : ℕ) :
    Waste.parameter I.W I.H I.sides.x I.sides.y n = restricted I n := by
  have product : min I.sides.x I.sides.y * max I.sides.x I.sides.y =
      I.sides.x * I.sides.y := by
    rcases le_total I.sides.x I.sides.y with ab|ba
    · rw [min_eq_left ab,max_eq_right ab]
    · rw [min_eq_right ba,max_eq_left ba,Nat.mul_comm]
  simp only [Waste.parameter,Waste.slack,Waste.normal,cp.gcd_eq_one,Nat.div_one,
    restricted,waste,product]
  have e : (I.W:ℤ)*I.H - (n:ℤ)*I.sides.x*I.sides.y =
      ((I.W*I.H:ℕ):ℤ) - ((n*(I.sides.x*I.sides.y):ℕ):ℤ) := by
    push_cast
    ring
  rw [e]
  omega

def center (A B u v : ℕ) := least (normalized A B u v)

def marked (A B u v n : ℕ) (code : Data) : Bool :=
  let C := center A B u v
  test (normalized A B u v) n &&
    accept C.W C.H C.sides.x C.sides.y n code

theorem marked_sound (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) {code : Data}
    (pass : marked A B u v n code = true) : RealPacks A B u v n := by
  obtain ⟨ok,_,_,eq,_⟩ := real_minimum hu hv A B
  simp only [marked,Bool.and_eq_true] at pass
  exact (eq n).mpr (bit_sound ok.1 ok.2 hn pass.2)

theorem marked_iff (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    RealPacks A B u v n ↔ ∃ code : Data,
      code.length ≤ 28230*(restricted (center A B u v) n)^3 ∧
        marked A B u v n code = true := by
  obtain ⟨ok,cp,_,eq,rule⟩ := real_minimum hu hv A B
  constructor
  · intro good
    have pass : test (normalized A B u v) n = true := by
      cases h : test (normalized A B u v) n with
      | true => rfl
      | false => exact False.elim ((rule n).1 h good)
    obtain ⟨code,size,read⟩ := (bit_bound ok.1 ok.2 hn).mp ((eq n).mp good)
    rw [parameter_eq cp] at size
    refine ⟨code,size,?_⟩
    simp only [marked,Bool.and_eq_true]
    exact ⟨pass,read⟩
  · exact fun ⟨_,_,pass⟩ => marked_sound hu hv hn pass

theorem restricted_minimum (hu : 0 < u) (hv : 0 < v)
    (h : test (normalized A B u v) n = true) (eq : Identical (raw A B u v) J)
    (ok : J.Ok) :
    restricted (center A B u v) n ≤ restricted J n ∧
    restricted (center A B u v) n ≤ restricted (primitive J) n := by
  obtain ⟨_,_,_,_,rule⟩ := real_minimum hu hv A B
  obtain ⟨le,prim⟩ := ((rule n).2 h).2 J ok eq
  exact ⟨max_le_max le_rfl (Int.toNat_le_toNat le),
    max_le_max le_rfl (Int.toNat_le_toNat prim)⟩

def recursive (J : Instance) (n : ℕ) (p : List ChainRuns.Node) (d : Option ℕ := none) :=
  ChainRuns.verify J.W J.H J.sides.x J.sides.y n p d

theorem recursive_sound (hu : 0 < u) (hv : 0 < v) (ok : J.Ok)
    (eq : Identical (raw A B u v) J) {p : List ChainRuns.Node} {d : Option ℕ}
    (pass : recursive J n p d = true) : RealPacks A B u v n := by
  obtain ⟨pos,same⟩ := norm_spec (A:=A) (B:=B) hu hv
  exact (normalize hu).mpr (((same.swap.trans eq).equivalent pos ok n).mpr
    (ChainRuns.verify_sound pass))

theorem recursive_iff (ok : J.Ok) (cp : J.sides.x.Coprime J.sides.y)
    (w : 0 < J.W) (h : 0 < J.H) (hn : 0 < n) :
    (∃ p, recursive J n p = true) ↔ Chains.Tree J.sides.x J.sides.y J.W J.H n := by
  simpa only [recursive,cp.gcd_eq_one,Nat.div_one] using
    ChainRuns.verify_tree_iff w h ok.1 ok.2 hn

theorem sparse_chain (hu : 0 < u) (hv : 0 < v) (hF : 0 < F)
    {p : List ChainRuns.Node} {d : Option ℕ}
    (pass : recursive (smallRatio (normalized A B u v) F) n p d = true) :
    RealPacks A B u v n := by
  obtain ⟨sp,e,-⟩ := real_sparse hu hv hF A B
  exact recursive_sound hu hv sp.valid e pass

#print axioms marked_sound
#print axioms marked_iff
#print axioms restricted_minimum
#print axioms recursive_sound
#print axioms recursive_iff
#print axioms sparse_chain
end PalletLoading.Least
