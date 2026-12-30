import PlaneCount
import PlaneSpokes
import Mathlib.Tactic.NormNum

/-!
# Exact real tests of the non-strict boundary cases

Two charged spokes coexist in a five-ray star. A three-column strip
has a free central base, an aligned inner point or no available base
depending on the common horizontal coordinate of the two poles.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge.Tests

def origin : Point := (0,0)
def e : Point := (1,0)
def n : Point := (0,1)
def w : Point := (-3,-1)
def d : Point := (-1,-1)
def s : Point := (-1,-3)
def fan : Finset Point := {e,n,w,d,s}
def first : Spoke := ⟨e,n,s⟩
def second : Spoke := ⟨n,w,e⟩

theorem first_star : Star origin fan first := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · norm_num [origin,first,e,n,area]
  · norm_num [origin,first,e,s,area]
  · simp [first,fan]
  · simp [first,fan]
  · simp [first,fan]
  · intro z hz
    simp only [fan,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [origin,first,e,n,w,d,s,Sector,area]
  · intro z hz
    simp only [fan,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [origin,first,e,n,w,d,s,Sector,area]

theorem second_star : Star origin fan second := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · norm_num [origin,second,n,w,area]
  · norm_num [origin,second,n,e,area]
  · simp [second,fan]
  · simp [second,fan]
  · simp [second,fan]
  · intro z hz
    simp only [fan,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [origin,second,e,n,w,d,s,Sector,area]
  · intro z hz
    simp only [fan,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [origin,second,e,n,w,d,s,Sector,area]

theorem five : 5 ≤ fan.card := by
  norm_num [fan,e,n,w,d,s,Finset.card_insert_of_not_mem]

theorem two_charges :
    Charged origin first ∧ Charged origin second ∧ ¬ Cross origin e n s ∧ ¬ Cross origin n w e ∧
      first.left = second.tip ∧ second.right = first.tip := by
  have a : Charged origin first := by norm_num [Charged,origin,first,n,s,area]
  have b : Charged origin second := by norm_num [Charged,origin,second,w,e,area]
  have ne : first.tip ≠ second.tip := by norm_num [first,second,e,n]
  have meet := first_star.adjacent second_star five a b ne
  refine ⟨a,b,fun ok => (not_lt_of_ge a) (first_star.side.cross_iff.mp ok).1,
    fun ok => (not_lt_of_ge b) (second_star.side.cross_iff.mp ok).1,?_⟩
  exact meet.resolve_right (fun t => (show first.right ≠ second.tip by
    norm_num [first,second,s,n]) t.1)

def strip (t : ℝ) : Strip :=
  ⟨(-2,0),(2,0),(t,1),(t,-1),[(-1,0),(1,0)]⟩

theorem valid (t : ℝ) : (strip t).Valid := by
  intro v hv
  simp only [strip,links,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl <;> constructor <;> norm_num [strip,area]

theorem center_free : (strip 0).CanChange := by
  refine Or.inl ⟨((-1,0),(1,0)),?_,origin,?_,?_⟩
  · simp [strip,links]
  · refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    apply Prod.ext <;> norm_num [origin]
  · refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    apply Prod.ext <;> norm_num [origin,strip]

theorem aligned_only :
    (strip 1).CanChange ∧
      ∀ v ∈ links (strip 1).src (strip 1).inner (strip 1).dst,
        ¬ Cross v.1 v.2 (strip 1).a (strip 1).b := by
  constructor
  · refine Or.inr ⟨(1,0),by simp [strip],1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    apply Prod.ext <;> norm_num [strip]
  · intro v hv
    rw [(valid 1 v hv).cross_iff]
    simp only [strip,links,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> norm_num [strip,area]

/-- An alignment at a terminal endpoint is not an internal alignment. -/
theorem terminal : ¬ (strip 2).CanChange ∧ (strip 2).pay = true ∧
    Charged (strip 2).dst ((strip 2).spoke true) := by
  have no : ¬ (strip 2).CanChange := by
    rintro (⟨v,hv,hit⟩|⟨z,hz,r,t,_,_,one,eq⟩)
    · rw [(valid 2 v hv).cross_iff] at hit
      simp only [strip,links,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> norm_num [strip,area] at hit
    · have e := congrArg Prod.fst eq
      simp only [strip,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> norm_num [strip] at e <;> linarith
  have right : (strip 2).pay = true := by norm_num [Strip.pay,strip,area]
  have claim := Strip.pays (valid 2) no
  rw [right] at claim
  exact ⟨no,right,claim⟩

#print axioms two_charges
#print axioms center_free
#print axioms aligned_only
#print axioms terminal
end PlaneCharge.Tests
