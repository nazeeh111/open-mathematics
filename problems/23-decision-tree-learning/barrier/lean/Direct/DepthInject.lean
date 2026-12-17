import Direct.DepthSelector
import Direct.DepthGroups
import Direct.DepthPrefix

/-! Inject the child families into the three root classes. Pins off
the pattern have no effect on equality of the canonical records. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Selector

set_option maxHeartbeats 1800000

open Direct.Primes.Flow (canonical_record)
variable {I : Type} [DecidableEq I] [Fintype I] {f : Bool → Fn I} {b c : Bool}
    {p r : Pattern I} {w : Bool → ℝ}

def weight (w : Bool → ℝ) (f : Fn I) (b : Bool) := mass w (allPrimes f b) Prod.fst Prod.snd

def slice (f : Bool → Fn I) (b : Bool) (u : Option Bool) :=
  portion (allPrimes (mux f) b) (decidePin Prod.fst Prod.snd none u)

theorem partition (f : Bool → Fn I) (b : Bool) (w : Bool → ℝ) :
    weight w (mux f) b = mass w (slice f b none) Prod.fst Prod.snd +
      mass w (slice f b (some false)) Prod.fst Prod.snd +
      mass w (slice f b (some true)) Prod.fst Prod.snd := by
  simp only [weight,slice,mass,portion,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases t : none ∈ j.1 <;> cases e : j.2 none <;> simp [decidePin,t,e]

theorem written {S : Finset (Place I)} {w : Input (Place I)}
    (t : tagged (mux f) b S w) :
    record S w ∈ allPrimes (mux f) b :=
  mem_filter.mpr ⟨mem_univ _,canonical_record _ _,t.1.transfer (agree_trim _ _),
    t.demands _ (agree_trim _ _)⟩

omit [Fintype I] in
theorem same_at {S T : Finset (Place I)} {x y : Input (Place I)}
    (h : record S x = record T y) : S = T ∧ Agrees S x y := by
  have eq : S = T := congrArg Prod.fst h
  subst T
  have e : trim S x = trim S y := congrArg Prod.snd h
  exact ⟨rfl,fun j hj => (agree_trim _ _ _ hj).symm.trans
    ((congrFun e j).trans (agree_trim _ _ _ hj))⟩

def single (c : Bool) (p : Pattern I) :=
  record (insert none (p.1.image (loc c))) (slot (fun _ => p.2) c)

theorem spelled (m : p ∈ allPrimes (f c) b) (a : Avoid (f (!c)) b) :
    single c p ∈ slice f b (some c) := by
  have t := with_root (mem_filter.mp m).2.2 a
  refine in_portion.mpr ⟨written t,?_⟩
  unfold decidePin single
  simp [record,trim,fixBits,slot]

theorem same_one (m : p ∈ allPrimes (f c) b) (n : r ∈ allPrimes (f c) b)
    (e : single c p = single c r) : p = r := by
  obtain ⟨eq,agree⟩ := same_at e
  apply (all_valid (f c) b).1 _ m _ n
  · ext i
    have same : loc c i ∈ insert none (p.1.image (loc c)) ↔
       loc c i ∈ insert none (r.1.image (loc c)) := by rw [eq]
    have ne : loc c i ≠ none := by simp [loc]
    simpa only [mem_insert,ne,false_or,member,true_and] using same
  intro i hi
  exact agree (loc c i) (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩))

theorem pay_single (pos : ∀ b, 0 ≤ w b) (a : Avoid (f (!c)) b) :
    weight w (f c) b*w c ≤ mass w (slice f b (some c)) Prod.fst Prod.snd := by
  let A := allPrimes (f c) b
  have incl : A.image (single c) ⊆ slice f b (some c) := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact spelled hu a
  have inj : Set.InjOn (single c) (↑A : Set (Pattern I)) :=
    fun _ m _ n e => same_one (f := f) (b := b) m n e
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f := fun z => cost w z.1 z.2) incl (fun _ _ _ => cost_nn pos _ _))
  rw [sum_image inj,weight,mass,sum_mul]
  apply sum_le_sum
  intro u _
  simp only [single,record,cost_record]
  rw [cost,cost,prod_insert (none_out _ _),prod_image (loc_inj c).injOn]
  exact (mul_comm _ _).le

def fromPair (u : Pattern I × Pattern I) (c : Bool) := if c then u.2 else u.1

def dual (u : Pattern I × Pattern I) := record (combo (fun c => (fromPair u c).1))
  (slot (fun c => (fromPair u c).2) false)

def pool (f : Bool → Fn I) (b : Bool) := allPrimes (f false) b ×ˢ allPrimes (f true) b

variable {u v : Pattern I × Pattern I}

theorem inside (m : u ∈ pool f b) (c : Bool) : fromPair u c ∈ allPrimes (f c) b := by
  cases c
  · exact (mem_product.mp m).1
  exact (mem_product.mp m).2

theorem cleared (m : u ∈ pool f b) : dual u ∈ slice f b none := by
  have t := combined_prime (f := f) (b := b) (S := fun c => (fromPair u c).1)
    (w := fun c => (fromPair u c).2) (fun c => (mem_filter.mp (inside m c)).2.2)
  exact in_portion.mpr ⟨written t,if_neg (absent _)⟩

theorem same_pair (m : u ∈ pool f b) (n : v ∈ pool f b) (e : dual u = dual v) : u = v := by
  obtain ⟨eq,agree⟩ := same_at e
  have both : ∀ c, fromPair u c = fromPair v c := by
    intro c
    apply (all_valid (f c) b).1 _ (inside m c) _ (inside n c)
    · ext i
      have aux : loc c i ∈ combo (fun d => (fromPair u d).1) ↔
          loc c i ∈ combo (fun d => (fromPair v d).1) := by rw [eq]
      simpa only [in_combo] using aux
    intro i hi
    exact agree (loc c i) (in_combo.mpr hi)
  exact Prod.ext (both false) (both true)

theorem pay_pair (pos : ∀ b, 0 ≤ w b) (f : Bool → Fn I) (b : Bool) :
    weight w (f false) b*weight w (f true) b ≤ mass w (slice f b none) Prod.fst Prod.snd := by
  have incl : (pool f b).image dual ⊆ slice f b none := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact cleared hu
  have inj : Set.InjOn dual (↑(pool f b) : Set (Pattern I × Pattern I)) :=
    fun _ m _ n e => same_pair (f := f) (b := b) m n e
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f := fun z => cost w z.1 z.2) incl (fun _ _ _ => cost_nn pos _ _))
  rw [sum_image inj,pool,sum_product]
  unfold weight mass
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  have dis : Disjoint (p.1.image (loc false)) (r.1.image (loc true)) := by
    apply disjoint_left.mpr
    intro j hj ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact Bool.noConfusion (member.mp ht).1
  simp only [dual,record,cost_record,combo,fromPair,Bool.false_eq_true,if_false,if_true]
  rw [cost,cost,cost,prod_union dis,prod_image (loc_inj false).injOn,
    prod_image (loc_inj true).injOn]
  exact le_rfl

end Direct.Primes.Depth.Selector
