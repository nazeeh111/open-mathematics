import Direct.DepthInject

/-! Double counting the reasons compatible with each input. Changing
the pin weights to 0 and 1 counts reasons at a specified corner. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Point

set_option maxHeartbeats 1800000

open Selector
variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {b : Bool}
    {x : Input I} {S : Finset I}

def reasons (f : Fn I) (x : Input I) := univ.filter fun S => Prime f S x

def through (f : Fn I) (b : Bool) (x : Input I) :=
  (allPrimes f b).filter fun p => Agrees p.1 x p.2

theorem write (p : Prime f S x) :
    record S x ∈ through f (f x) x := by
  have same := agree_trim S x
  have t : tagged f (f x) S (trim S x) := ⟨p.transfer same,p.1 _ same⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Flow.canonical_record _ _,t⟩,
    fun i hi => (same i hi).symm⟩

theorem image (f : Fn I) (x : Input I) :
    (reasons f x).image (fun S => record S x) = through f (f x) x := by
  ext p
  constructor
  · intro mem
    obtain ⟨S,m,rfl⟩ := mem_image.mp mem
    exact write (mem_filter.mp m).2
  intro mem
  obtain ⟨q,a⟩ := mem_filter.mp mem
  obtain ⟨_,can,t⟩ := mem_filter.mp q
  exact mem_image.mpr ⟨p.1,mem_filter.mpr ⟨mem_univ _,t.1.transfer a⟩,
    (canonical _ _ can a).symm⟩

theorem image_size (f : Fn I) (x : Input I) :
    (reasons f x).card = (through f (f x) x).card := by
  have inj : Function.Injective (fun S : Finset I => record S x) :=
    fun _ _ h => congrArg Prod.fst h
  rw [← image,card_image_of_injective _ inj]

theorem input_count (f : Fn I) (x : Input I) :
    ((reasons f x).card:ℝ) ≤ ((through f false x).card:ℝ)+(through f true x).card := by
  rw [image_size]
  cases f x
  · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

def half (_ : Bool) : ℝ := 1/2
def unit (v : Bool) : ℝ := if v then 1 else 0

theorem incidences (f : Fn I) (b : Bool) :
    ∑ x, ((through f b x).card:ℝ) ≤ (Fintype.card (Input I):ℝ)*weight half f b := by
  let V := allPrimes f b
  let g := fun (p : Pattern I) (x : Input I) =>
    if Agrees p.1 x p.2 then (1:ℝ) else 0
  have e : ∀ x, ((through f b x).card:ℝ) = ∑ p ∈ V, g p x := by
    intro x
    simp only [V,through,g,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [e,Selector.weight,mass,mul_sum]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro p _
  let C := univ.filter fun x => Agrees p.1 x p.2
  have power : C.card * 2^p.1.card ≤ Fintype.card (Input I) :=
    pinned_bound C p.1 p.2 fun _ m => (mem_filter.mp m).2
  have eq : ∑ x, g p x = (C.card:ℝ) := by
    simp only [g,C,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq,cost]
  simp only [half,prod_const,div_pow,one_pow,← mul_div_assoc,mul_one]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast power

theorem countAt (f : Fn I) (b : Bool) :
    weight unit f b = ((through f b (fun _ => true)).card:ℝ) := by
  have e : ∀ p : Pattern I, cost unit p.1 p.2 =
      if Agrees p.1 (fun _ => true) p.2 then 1 else 0 := by
    intro p
    unfold cost
    split
    · rename_i h
      exact prod_eq_one fun i hi => by simp [unit,← h i hi]
    rename_i no
    unfold Agrees at no
    push_neg at no
    obtain ⟨i,hi,ne⟩ := no
    apply prod_eq_zero hi
    have v : p.2 i = false := by revert ne;cases p.2 i <;> decide
    simp [unit,v]
  unfold Selector.weight mass through
  simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end Direct.Primes.Depth.Point
