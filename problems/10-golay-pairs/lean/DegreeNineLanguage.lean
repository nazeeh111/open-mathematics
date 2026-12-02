import DegreeNine.Part0
import DegreeNine.Part1
import DegreeNine.Part2
import DegreeNine.Part3
import DegreeNine.Part4
import DegreeNine.Part5
import DegreeNine.Part6
import DegreeNine.Reciprocal
import DegreeNine.RootSwap
import DegreeNine.Filters

namespace DegreeNineLanguage
open QuarticBlock FilterLanguage BlockFilterCore Golay

def codes : List Code :=
  DegreeNinePart0.codes ++
  DegreeNinePart1.codes ++
  DegreeNinePart2.codes ++
  DegreeNinePart3.codes ++
  DegreeNinePart4.codes ++
  DegreeNinePart5.codes ++
  DegreeNinePart6.codes

private theorem evidence (c : Code) (hc : c∈codes) :
    (∃ rows, checked ⟨20,9,5,c⟩ rows=true) ∧ gramCheck 20 c=true := by
  simp only [codes,List.mem_append,or_assoc] at hc
  rcases hc with h | h | h | h | h | h | h
  · exact DegreeNinePart0.evidence c h
  · exact DegreeNinePart1.evidence c h
  · exact DegreeNinePart2.evidence c h
  · exact DegreeNinePart3.evidence c h
  · exact DegreeNinePart4.evidence c h
  · exact DegreeNinePart5.evidence c h
  · exact DegreeNinePart6.evidence c h

def representatives : List (List Nat) := (codes.filter (fun c => c.root==2)).map Code.filter

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The eight direct root-two representatives include one member of each
normalized reciprocal pair. Every signed row swap is checked on all ten taps. -/
theorem field_coverage : filters.all (fun v => representatives.any (fun w =>
  (w==v) || (DegreeNineReciprocal.compatible w v false || DegreeNineReciprocal.compatible w v true)))=true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem direct_list : representatives=filters.take 8 := by decide +kernel

def normalizedReciprocal (w : List Nat) : List Nat :=
  let rev := w.reverse
  let leading := rev.head?.getD 0
  let inv := ([1,2,3,4].find? (fun i => (i*leading)%5==1)).getD 0
  rev.map (fun h => (inv*h)%5)

set_option maxRecDepth 20000 in
theorem reciprocal_pairing : representatives.map normalizedReciprocal=filters.drop 8 := by decide +kernel

set_option maxRecDepth 10000 in
theorem sixteen_distinct_filters : filters.length=16 ∧ filters.Nodup := by decide +kernel

/-- Original finite polynomial equation for a degree-nine filter at a signed
root. The last three code fields specify block output only and do not occur
in this modular input equation. -/
def modularEquation (root : Nat) (w : List Nat) (n : Nat) (x y : Row) :=
  equation ⟨20,9,5,⟨root,w,0,0,0⟩⟩ n x y

theorem code_descent (n : Nat) (c : Code) (hc : c∈codes) (x y : Row)
    (hx : binary n x) (hy : binary n y) (h : complementary n x y)
    (he : equation ⟨20,9,5,c⟩ n x y) :
    ∃ m, n=m*20 ∧ ∃ e f, binary m e ∧ binary m f ∧ complementary m e f := by
  obtain ⟨⟨table,valid⟩,gram⟩ := evidence c hc
  obtain ⟨outer,shape⟩ := checked_rows ⟨20,9,5,c⟩ table valid n x y hx hy he
  exact descend ⟨20,9,5,c⟩ (by change 0<20; decide) n x y hx hy h (checked_gram 20 (by decide) c gram) outer shape

private theorem direct_descent (n : Nat) (w : List Nat) (hw : w∈representatives) (x y : Row)
    (hx : binary n x) (hy : binary n y) (h : complementary n x y)
    (he : modularEquation 2 w n x y) :
    n=20*(n/20) ∧ ∃ e f, binary (n/20) e ∧ binary (n/20) f ∧ complementary (n/20) e f := by
  obtain ⟨c,hf,eq⟩:=List.mem_map.mp hw
  obtain ⟨hc,hr⟩:=List.mem_filter.mp hf
  have root : c.root=2 := eq_of_beq hr
  have actual : modularEquation c.root c.filter n x y := by simpa only [root,eq] using he
  have valid : equation ⟨20,9,5,c⟩ n x y := actual
  obtain ⟨m,hm,pair⟩ := code_descent n c hc x y hx hy h valid
  have div : n/20=m := by omega
  rw [div]
  exact ⟨by omega,pair⟩

private theorem base_descent (n : Nat) (v : List Nat) (hv : v∈filters) (x y : Row)
    (hx : binary n x) (hy : binary n y) (h : complementary n x y)
    (he : modularEquation 2 v n x y) :
    n=20*(n/20) ∧ ∃ e f, binary (n/20) e ∧ binary (n/20) f ∧ complementary (n/20) e f := by
  obtain ⟨w,hw,how⟩:=List.any_eq_true.mp (List.all_eq_true.mp field_coverage v hv)
  simp only [Bool.or_eq_true,beq_iff_eq] at how
  have swapped (neg : Bool) (ok : DegreeNineReciprocal.compatible w v neg=true) :
      n=20*(n/20) ∧ ∃ e f, binary (n/20) e ∧ binary (n/20) f ∧ complementary (n/20) e f := by
    obtain ⟨ha,hb,hc⟩:=DegreeNineReciprocal.change_rows n neg x y hx hy h
    exact direct_descent n w hw _ _ ha hb hc (DegreeNineReciprocal.change_equation w v neg ok n x y he)
  rcases how with eq|hf|ht
  · subst v; exact direct_descent n w hw x y hx hy h he
  · exact swapped false hf
  · exact swapped true ht

/-- A binary Golay pair whose ordinary finite rows obey the modular equation
for any listed filter at either root descends to one twentieth of its length.
Root three is transported by negating the second input row over the integers. -/
theorem degree_nine_modular_descent (n : Nat) (w : List Nat) (root : Nat)
    (hw : w∈filters) (hr : root=2 ∨ root=3) (x y : Row)
    (hx : binary n x) (hy : binary n y) (h : complementary n x y)
    (he : modularEquation root w n x y) :
    n=20*(n/20) ∧ ∃ e f, binary (n/20) e ∧ binary (n/20) f ∧ complementary (n/20) e f := by
  rcases hr with rfl|rfl
  · exact base_descent n w hw x y hx hy h he
  · exact base_descent n w hw x (fun i=> -y i) hx (RootSwapFive.neg_binary n y hy)
      (RootSwapFive.neg_complementary n x y h) (RootSwapFive.equation_three_to_two 20 9 n w x y he)

/-- No least positive Golay length outside the generated family can satisfy
one of these 32 ordinary modular filter conditions. -/
theorem least_outside_excluded (n : Nat) (hn : 0<n) (outside : ¬family n)
    (least : ∀ m, 0<m → m<n → (∃ a b, binary m a ∧ binary m b ∧ complementary m a b) → family m)
    (w : List Nat) (root : Nat) (hw : w∈filters) (hr : root=2 ∨ root=3)
    (x y : Row) (hx : binary n x) (hy : binary n y) (h : complementary n x y)
    (he : modularEquation root w n x y) : False := by
  obtain ⟨hm,pair⟩ := degree_nine_modular_descent n w root hw hr x y hx hy h he
  obtain ⟨a,b,c,hfam⟩:=least (n/20) (by omega) (by omega) pair
  apply outside
  refine ⟨a+1,b+1,c,?_⟩
  calc
    n = (2*10)*(n/20) := hm
    _ = (2*10)*(2^a*10^b*26^c) := by rw [hfam]
    _ = 2^(a+1)*10^(b+1)*26^c := by rw [Nat.pow_succ,Nat.pow_succ]; ac_rfl

#print axioms field_coverage
#print axioms degree_nine_modular_descent
#print axioms least_outside_excluded
end DegreeNineLanguage
