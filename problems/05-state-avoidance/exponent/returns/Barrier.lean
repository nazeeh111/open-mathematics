import Returns

/- The cost of any certificate using the entire prefix rank.
   The two assumptions describe local visits and movement on the path.
   Their instantiation for the binary tables is proved in the note. -/
namespace Avoidance.Returns

variable {S A : Type} (δ : S → A → S) (q : S) [DecidableEq S]

def LocalCover (F : Nat) : Prop :=
  ∀ v : List A, v.length ≤ F → ∃ B : List S, B.length ≤ 4 ∧ Cover δ q B v

private theorem split (F : Nat) (E : List (List A)) :
    (E.filter (fun x => decide (x.length < F))).length +
    (E.filter (fun x => decide (F ≤ x.length))).length = E.length := by
  induction E with
  | nil => rfl
  | cons x E ih =>
    by_cases h : x.length < F
    · simp [h,Nat.not_le_of_gt h]; omega
    · simp [h,Nat.le_of_not_gt h]; omega

theorem windows {F : Nat} (localFour : LocalCover δ q F) (positive : 0 < F)
    {v : List A} {E : List (List A)} (cuts : Cuts δ q v E) :
    F * E.length ≤ 4 * (v.length + F) := by
  induction v using WellFounded.induction (measure (List.length (α:=A))).wf generalizing E with
  | h v ih =>
    by_cases short : v.length ≤ F
    · obtain ⟨B,b,c⟩ := localFour v short
      have t := Nat.mul_le_mul_left F (Nat.le_trans (capacity δ q cuts c) b)
      omega
    let L := E.filter fun u => decide (u.length < F)
    let R := E.filter fun u => decide (F ≤ u.length)
    have first : Cuts δ q (v.take F) L := by
      refine ⟨?_,cuts.separate.sublist List.filter_sublist⟩
      intro u hu
      obtain ⟨a,b⟩ := List.mem_filter.mp hu
      have s : u.length < F := of_decide_eq_true b
      rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left (Nat.le_of_lt s)]
      exact List.prefix_iff_eq_take.mp (cuts.pos _ a)
    have last : Cuts δ q (v.drop F) (R.map (List.drop F)) := by
      constructor
      · intro x hx
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hx
        obtain ⟨a,b⟩ := List.mem_filter.mp mu
        have s : F ≤ u.length := of_decide_eq_true b
        obtain ⟨t,eq⟩ := cuts.pos _ a
        rw [←eq,List.drop_append_of_le_length s]
        exact List.prefix_append _ _
      · rw [List.pairwise_map]
        have sep : R.Pairwise (apart δ q) := cuts.separate.sublist List.filter_sublist
        apply List.Pairwise.imp_of_mem _ sep
        intro x y _ my rel
        have s : F ≤ y.length := of_decide_eq_true (List.mem_filter.mp my).2
        obtain ⟨t,eq,m⟩ := rel
        exact ⟨t,by rw [eq,List.drop_append_of_le_length s],m⟩
    have less : (v.drop F).length < v.length := by rw [List.length_drop]; omega
    have t := ih (v.drop F) less last
    rw [List.length_map,List.length_drop] at t
    obtain ⟨B,b,c⟩ := localFour (v.take F) (by rw [List.length_take]; omega)
    have z := Nat.mul_le_mul_left F (Nat.le_trans (capacity δ q first c) b)
    have len : L.length + R.length = E.length := split F E
    rw [←len,Nat.mul_add]
    omega

/- At most h single exits and t adjacent swaps can reduce the sum
   of surviving heights. Here r is the size of the prefix image. -/
theorem cost {h F bits t r : Nat} (large : 32 ≤ h) (positive : 0 < F)
    (localFour : LocalCover δ q F) {p v : List A} {E : List (List A)}
    (cuts : Cuts δ q v E) (enough : r < E.length)
    (path : h*(h+1) ≤ 2*h*r + 2*h + 2*t) (price : bits*t ≤ p.length) :
    bits*(h*h) ≤ 8*p.length ∨ F*h ≤ 32*v.length := by
  by_cases small : 4*r ≤ h
  · left
    have u := Nat.mul_le_mul_left h small
    have a : 8*h ≤ h*h := Nat.mul_le_mul_right _ (by omega : 8 ≤ h)
    rw [Nat.mul_add,Nat.mul_one] at path
    rw [Nat.mul_left_comm] at u
    rw [Nat.mul_assoc 2 h r] at path
    have hh : h*h ≤ 8*t := by omega
    have j := Nat.mul_le_mul_left bits hh
    rw [Nat.mul_left_comm bits 8 t] at j
    omega
  · right
    have a := windows δ q localFour positive cuts
    have b := Nat.mul_le_mul_left F (by omega : h ≤ 4*E.length)
    have c := Nat.mul_le_mul_left F large
    rw [Nat.mul_left_comm F 4] at b
    omega

end Avoidance.Returns

#print axioms Avoidance.Returns.windows
#print axioms Avoidance.Returns.cost
