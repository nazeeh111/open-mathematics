import Direct.DepthRows
import Direct.DepthAverage
import Direct.DepthAnchor

/-! Check the extremum against the sum over canonical inclusion-minimal
forcing assignments of a given sign. There is no dimension bound. -/

open Finset
open scoped Classical
noncomputable section
namespace CheckDepth

abbrev Cube (I : Type) := I → Bool

def Stable {I : Type} (f : Cube I → Bool) (S : Finset I) (x : Cube I) :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = f x

def IsPrime {I : Type} (f : Cube I → Bool) (S : Finset I) (x : Cube I) :=
  Stable f S x ∧ ∀ T ⊂ S, ∃ y, (∀ i ∈ T, y i = x i) ∧ f y ≠ f x

open Direct.Primes

variable {I J : Type}

theorem exact_prime (f : Cube I → Bool) (S : Finset I) (x : Cube I) :
    IsPrime f S x ↔ Prime f S x := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · intro T sub mono
    by_contra no
    obtain ⟨y,agree,ne⟩ := h.2 T ⟨sub,no⟩
    exact ne (mono y agree)
  intro T proper
  by_contra! all
  exact proper.2 (h.2 _ proper.1 all)


abbrev Tree := UniformBarrier.Tree

def dpth {I : Type} : Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => 1 + max (dpth l) (dpth r)

theorem same_height (T : Tree I) : dpth T = Direct.Oracle.height T := by
  induction T with
  | leaf => rfl
  | ask i l r a b => rw [dpth,Direct.Oracle.height,a,b]

def varies (f : Cube I → Bool) := ∃ x y, f x ≠ f y

def rate (a v : ℝ) (c : Bool) := if c then a else v

def extremal (a v : ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => max (extremal a v d + a) (extremal a v d ^ 2 + (a+v)*extremal a v d)

theorem recursive (a v : ℝ) (d : ℕ) : Depth.best (rate a v) d = extremal a v d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Depth.best,extremal,ih]; rfl

def Z [Fintype I] [DecidableEq I] (b : Bool) (a v : ℝ) (f : Cube I → Bool) : ℝ :=
  ∑ p ∈ (univ : Finset (Finset I × Cube I)).filter (fun p =>
    (∀ i, i ∉ p.1 → p.2 i = false) ∧ IsPrime f p.1 p.2 ∧ f p.2 = b),
      ∏ i ∈ p.1, (if p.2 i then a else v)

theorem as_sum [Fintype I] [DecidableEq I] (b : Bool) (a v : ℝ) (f : Cube I → Bool) :
    Z b a v f = Depth.Selector.weight (rate a v) f b := by
  unfold Z Depth.Selector.weight Depth.mass Depth.allPrimes
  apply sum_congr
  · apply filter_congr
    intro p _
    rw [exact_prime]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro t
      funext i
      by_cases mem : i ∈ p.1
      · exact (agree_trim _ _ _ mem).symm
      simp [trim,Direct.Oracle.fixBits,mem,t i mem]
    intro e i out
    exact (congrFun e _).trans (if_neg out)
  intro p _
  rfl

theorem pos_rate {a v : ℝ} (pos : 0 < a) (vp : 0 ≤ v) : ∀ c, 0 ≤ rate a v c := by
  intro c
  cases c
  · exact vp
  exact pos.le

theorem upper [Fintype I] [DecidableEq I] {d : ℕ} {a v : ℝ} (b : Bool)
    (pos : 0 < a) (vp : 0 ≤ v) (le : v ≤ a) (T : Tree I)
    (small : dpth T ≤ d) (live : varies T.run) :
    Z b a v T.run ≤ extremal a v d := by
  obtain ⟨x,y,h⟩ := live
  have diff : Depth.Avoid T.run b := by
    by_cases e : T.run y = b
    · exact ⟨x,fun g => h (g.trans e.symm)⟩
    exact ⟨y,e⟩
  rw [as_sum]
  rw [same_height] at small
  have k := Depth.one_label (pos_rate pos vp) le T small diff (Depth.all_valid T.run b)
  rwa [recursive] at k

theorem attained {d : ℕ} {a v : ℝ} (b : Bool) (pos : 0 < a) (vp : 0 ≤ v)
    (le : v ≤ a) (big : 1 ≤ d) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (T : Tree I),
      dpth T ≤ d ∧ varies T.run ∧ Z b a v T.run = extremal a v d := by
  obtain ⟨I,dec,fin,f,⟨T,cost,rfl⟩,⟨y,ne⟩,exactly⟩ :=
    Depth.Selector.optimal _ (pos_rate pos vp) le b d
  have live : ∃ x, T.run x = b := by
    by_contra! bad
    have nil : Depth.allPrimes T.run b = ∅ :=
      eq_empty_iff_forall_not_mem.mpr fun p h => bad p.2 (mem_filter.mp h).2.2.2
    have hp : 0 < Depth.best (rate a v) d := by
      cases d with
      | zero => omega
      | succ => exact Depth.Selector.positive (pos_rate pos vp) pos _
    rw [Depth.Selector.weight,nil,Depth.mass,sum_empty] at exactly
    exact hp.ne exactly
  obtain ⟨x,yes⟩ := live
  refine ⟨I,dec,fin,T,by rwa [same_height],⟨y,x,by rwa [yes]⟩,?_⟩
  rw [as_sum,exactly,recursive]

theorem accepted {d : ℕ} {a v : ℝ} (b : Bool) (pos : 0 < a) (vp : 0 ≤ v)
    (le : v ≤ a) (big : 1 ≤ d) :
    (∀ (I : Type) [DecidableEq I] [Fintype I] (T : Tree I),
       dpth T ≤ d → varies T.run → Z b a v T.run ≤ extremal a v d) ∧
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (T : Tree I),
      dpth T ≤ d ∧ varies T.run ∧ Z b a v T.run = extremal a v d :=
  ⟨fun _ _ _ => upper b pos vp le,attained b pos vp le big⟩

theorem cutoff [Fintype I] [DecidableEq I] {r k t : ℕ} (T : Tree I)
    (P : J → Finset I) (x : J → Cube I) (A : Finset J)
    (small : dpth T ≤ r+k) (pos : 0 < k)
    (primes : ∀ j ∈ A, IsPrime T.run (P j) (x j))
    (unique : ∀ j ∈ A, ∀ u ∈ A, P j = P u → (∀ i ∈ P j, x j i = x u i) → j = u)
    (short : ∀ j ∈ A, (P j).card ≤ t) :
    (A.card:ℝ) ≤ 2*(1+2/(k:ℝ))^(2^r-1 : ℕ)*(k:ℝ)^t := by
  rw [same_height] at small
  have v : Valid A P x T.run := ⟨unique,fun j h => (exact_prime _ _ _).mp (primes _ h)⟩
  exact Depth.count small pos v t short

theorem rows (r t k : ℕ) (tr : 0 < t) (enough : t ≤ 2^r) :
    ∃ (T : Tree (Fin r ⊕ Fin t × Fin k))
      (P : (Fin t → Fin k) → Finset (Fin r ⊕ Fin t × Fin k)),
      dpth T ≤ r+k ∧ Function.Injective P ∧
      (∀ g, (P g).card = t ∧ IsPrime T.run (P g) (fun _ => true)) ∧
      Fintype.card (Fin t → Fin k) = k^t := by
  obtain ⟨T,P,cap,inj,each,count⟩ := Depth.Address.many r t k tr enough
  refine ⟨T,P,by rwa [same_height],inj,?_,count⟩
  exact fun g => ⟨(each g).1,(exact_prime _ _ _).mpr (each g).2⟩


def howMany [Fintype I] (f : Cube I → Bool) (x : Cube I) :=
  (univ.filter (fun S => IsPrime f S x)).card

theorem count_eq [Fintype I] [DecidableEq I] (f : Cube I → Bool) (x : Cube I) :
    howMany f x = (Depth.Point.reasons f x).card := by
  simp only [howMany,Depth.Point.reasons,exact_prime]

def seq : ℕ → ℕ
  | 0 => 1
  | j+1 => seq j * (seq j + 1)

theorem matches_peak (j : ℕ) : Depth.Point.peak j = seq j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Depth.Point.peak,seq,ih]

theorem one_input (j : ℕ) :
    (∀ (I : Type) [DecidableEq I] [Fintype I] (T : Tree I),
       dpth T ≤ j+1 → ∀ x, howMany T.run x ≤ seq j) ∧
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (T : Tree I) (x : Cube I),
       dpth T ≤ j+1 ∧ howMany T.run x = seq j := by
  constructor
  · intro I dec fin T h x
    rw [same_height] at h
    rw [count_eq,← matches_peak]
    exact Depth.Point.point_bound T x h
  obtain ⟨I,dec,fin,T,h,e⟩ := Depth.Point.attains j
  exact ⟨I,dec,fin,T,fun _ => true,by rwa [same_height],by rw [count_eq,e,matches_peak]⟩

/-- At depth n+3 some input is at least one full unit below the
unrounded proposed simultaneous lower bound. -/
theorem simultaneous [DecidableEq I] [Fintype I] (n : ℕ) (T : Tree I)
    (small : dpth T ≤ n+3) :
    ((∑ x, (howMany T.run x:ℝ)) ≤
         (Fintype.card (Cube I):ℝ)*2^(2^(n+1) : ℕ)) ∧
    ∃ x, howMany T.run x ≤ 2^(2^(n+1) : ℕ) ∧
         (howMany T.run x:ℝ)+1 ≤ (3/2:ℝ)^(2^(n+2) : ℕ) := by
  rw [same_height] at small
  have r : Depth.Realized (n+3) T.run := ⟨T,small,rfl⟩
  constructor
  · simpa only [count_eq,Depth.Point.limit,Nat.cast_pow,Nat.cast_ofNat] using
      Depth.Point.mean r
  obtain ⟨x,e⟩ := Depth.Point.small_input r
  refine ⟨x,by rw [count_eq];exact e,?_⟩
  rw [count_eq]
  exact le_trans (add_le_add (Nat.cast_le.mpr e) le_rfl) (Depth.Point.strict n)

#print axioms one_input
#print axioms simultaneous
#print axioms Depth.Point.mean

#print axioms accepted
#print axioms cutoff
#print axioms rows
#print axioms Depth.Selector.optimal
#print axioms Depth.upper
#print axioms Depth.prefix_estimate
#print axioms Depth.remainder
end CheckDepth
