import Direct.FairAddress
import Direct.FairParity

/-!
Each copy of the order-j table supplies one letter from an alphabet
of size exactly 2^width. Equality with a specified letter need not
use the full search routine.
-/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Gate
noncomputable section
namespace Direct.Read
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8000

def firstCode : Code gate 4 5 := by
  let u (x : Input Index) (i : Index) := (x i, ())
  have h (i : Index) : Can Index (fun x => u x i) 1 :=
    (Can.read i).map (fun b => (b, ()))
  exact combine u (w := 1) (by simp) h
    (fun i a => by
      convert (h i).map (fun t => decide (t = a)) using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq])

variable {I : Type} {f : Input I → Bool} {w d : ℕ}

def Code.grow (C : Code f w d) :
    Code (compose gate f) (4*w) (5*d) := by
  let u (x : Input (Index × I)) (i : Index) :=
    (f (block x i), C.extra (block x i))
  exact combine u C.count
    (fun i => C.search.reindex (fun j => (i,j)))
    (fun i a => (C.test a).reindex (fun j => (i,j)))

def level : ∀ j, Code (stage j).target (4^(j+1)) (5^(j+1))
  | 0 => firstCode
  | j+1 => by
    rw [pow_succ' (4:ℕ) (j+1),pow_succ' (5:ℕ) (j+1)]
    exact (level j).grow

theorem allParities (r : ℕ) : Can (Fin r) (Width.parity r) r := by
  have a := Can.batch (fun x : Input (Fin r) => x) (k := 1) (fun i => Can.read i)
  rw [mul_one] at a
  exact a.map (Width.parity r)

/-- An integer name for every word, ordered by any fixed bijection. -/
def Code.number (C : Code f w d) :=
  Fintype.equivFinOfCardEq C.count

def Code.symbol (C : Code f w d) (x : Input I) : ℕ :=
  (C.number (f x, C.extra x)).val

theorem Code.width (C : Code f w d) (x : Input I) : C.symbol x < 2^w :=
  (C.number (f x, C.extra x)).isLt

theorem Code.bit (C : Code f w d) (x y : Input I) (e : C.symbol x = C.symbol y) :
    f x = f y :=
  congrArg Prod.fst (C.number.injective (Fin.ext e))

theorem Code.read (C : Code f w d) : Can I C.symbol d :=
  C.search.map (fun z => (C.number z).val)

theorem Code.matches (C : Code f w d) (a : ℕ) :
    Can I (fun x => decide (C.symbol x = a)) w := by
  by_cases h : a < 2^w
  · let t : Fin (2^w) := ⟨a,h⟩
    convert C.test (C.number.symm t) using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [Equiv.eq_symm_apply]
    exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have e (x : Input I) : C.symbol x ≠ a := fun eq => h (eq ▸ C.width x)
  simp only [e,decide_false]
  exact Can.const _ _

end Direct.Read
