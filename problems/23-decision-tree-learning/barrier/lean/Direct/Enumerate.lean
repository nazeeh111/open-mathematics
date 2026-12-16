import Direct.PrimeCount

/-! A finite search for both signs. It branches on a literal in one
common moving block. The efficient polynomial implementation is separate. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes
variable {I : Type} [DecidableEq I] {f : Fn I}
  {a w : ℕ} {S : Finset I} {x y : Input I}

abbrev Pattern (I : Type) := Finset I × Input I
def trim (S : Finset I) (x : Input I) := fixBits S x (fun _ => false)
def record (S : Finset I) (x : Input I) : Pattern I := (S,trim S x)
def extend (z : I × Bool) (p : Pattern I) : Pattern I :=
  (insert z.1 p.1, Function.update p.2 z.1 z.2)

theorem agree_trim (S : Finset I) (x : Input I) : Agrees S (trim S x) x :=
  fun _ h => if_pos h

theorem extend_trim {i : I} (mem : i ∈ S) :
    extend (i,x i) (record (S.erase i) x) = record S x := by
  refine Prod.ext (insert_erase mem) ?_
  funext j
  by_cases h : j = i
  · subst j
    simp [record,trim,fixBits,extend,mem]
  simp [extend,record,trim,fixBits,h]

omit [DecidableEq I] in
theorem Mono.transfer (m : Mono f S x) (eq : Agrees S y x) : Mono f S y :=
  fun z agree => (m z (fun i p => (agree i p).trans (eq i p))).trans (m y eq).symm

omit [DecidableEq I] in
theorem Prime.transfer (m : Prime f S x) (eq : Agrees S y x) : Prime f S y := by
  refine ⟨m.1.transfer eq,?_⟩
  exact fun R sub good => m.2 R sub (good.transfer (fun i p => (eq i (sub p)).symm))

theorem canonical (p : Pattern I) (x : Input I)
    (exactly : p.2 = trim p.1 p.2) (eq : Agrees p.1 x p.2) :
    p = record p.1 x := by
  refine Prod.ext rfl ?_
  funext i
  apply Eq.trans (congrFun exactly i)
  by_cases h : i ∈ p.1
  · simp [record,trim,fixBits,h,eq i h]
  simp [record,trim,fixBits,h]

def GoodBlock (f : Fn I) (a : ℕ) (S : Finset I) :=
  S.card ≤ a ∧ ∀ x, Moves f S x

def block (f : Fn I) (a : ℕ) : Finset I :=
  if h : ∃ S, GoodBlock f a S then h.choose else ∅

omit [DecidableEq I] in
theorem block_size (f : Fn I) (a : ℕ) : (block f a).card ≤ a := by
  rw [block]
  split
  · next h => exact h.choose_spec.1
  simp

variable [Fintype I]

def search (a : ℕ) (f : Fn I) : ℕ → Finset (Pattern I)
  | 0 => {(∅, fun _ => false)}
  | w+1 =>
    if Flat f then {(∅, fun _ => false)}
    else ((block f a) ×ˢ (univ : Finset Bool)).biUnion
      (fun z => (search a (step f z.1 z.2) w).image (extend z))

def catalogue (a w : ℕ) (f : Fn I) :=
  (search a f w).filter fun p =>
    p.1.card ≤ w ∧ p.2 = trim p.1 p.2 ∧ Prime f p.1 p.2

theorem search_size (f : Fn I) (pos : 0 < a) (w : ℕ) :
    (search a f w).card ≤ (2*a)^w := by
  induction w generalizing f with
  | zero => simp [search]
  | succ w ih =>
    rw [search]
    split
    · rw [card_singleton]
      exact Nat.pow_pos (Nat.mul_pos (by decide) pos)
    refine card_biUnion_le.trans ?_
    have cap : (block f a ×ˢ (univ : Finset Bool)).card ≤ 2*a := by
      rw [card_product,card_univ,Fintype.card_bool,mul_comm]
      exact Nat.mul_le_mul_left _ (block_size f a)
    refine le_trans (sum_le_sum (fun z _ => card_image_le.trans (ih (step f z.1 z.2)))) ?_
    rw [sum_const,nsmul_eq_mul,pow_succ']
    exact Nat.mul_le_mul_right _ cap

theorem complete (h : Low a f) (p : Prime f S x) (size : S.card ≤ w) :
    record S x ∈ search a f w := by
  induction w generalizing S f with
  | zero =>
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    simp [empty,record,search,trim,funext_iff,fixBits]
  | succ w ih =>
    rw [search]
    split
    next flat => simp [p.empty flat,record,trim,funext_iff,fixBits]
    next varies =>
      have ex : ∃ T, GoodBlock f a T := crossing h varies
      have all : ∀ u, Moves f (block f a) u := by
        rw [block,dif_pos ex]
        exact ex.choose_spec.2
      obtain ⟨i,selected,mem⟩ := p.1.hit all
      have sz : (S.erase i).card ≤ w := by rw [card_erase_of_mem mem]; omega
      have child := ih (step_low h) (p.down mem rfl) sz
      exact mem_biUnion.mpr ⟨(i,x i),mem_product.mpr ⟨selected,mem_univ _⟩,
        mem_image.mpr ⟨_,child,extend_trim mem⟩⟩

theorem exact_patterns (h : Low a f) :
    record S x ∈ catalogue a w f ↔ S.card ≤ w ∧ Prime f S x := by
  constructor
  · intro e
    obtain ⟨_,size,_,p⟩ := mem_filter.mp e
    exact ⟨size,p.transfer (fun i m => (agree_trim S x i m).symm)⟩
  rintro ⟨size,p⟩
  refine mem_filter.mpr ⟨complete h p size,size,?_,p.transfer (agree_trim S x)⟩
  funext i
  by_cases m : i ∈ S <;> simp [record,trim,fixBits,m]

theorem catalogue_kraft (h : Low a f) (w : ℕ) :
    (∑ p ∈ catalogue a w f, (2*a)^(w-p.1.card)) ≤ (2*a)^w := by
  refine kraft (P := Prod.fst) (x := Prod.snd) h ?_
    (fun _ hp => (mem_filter.mp hp).2.2.2) (fun _ hp => (mem_filter.mp hp).2.1)
  intro p hp q hq same agree
  have left := canonical p q.2 (mem_filter.mp hp).2.2.1 (fun i e => (agree i e).symm)
  have right := canonical q q.2 (mem_filter.mp hq).2.2.1 (fun _ _ => rfl)
  rw [same] at left
  exact left.trans right.symm

end Direct.Primes
