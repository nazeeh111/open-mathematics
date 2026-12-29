import PlaneCluster
import PlaneBoards

/-!
# Removing the extreme-point input from the interior certificate

The board's pole bytes are needed only for sides which are actually
expanded and whose special bit is clear. The order of these two recorded
poles is immaterial. All numerical and incidence conditions on a
particular set of sides are read from qualifies.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge.Interior
open InteriorCharges

def RecordedPole (B : Board) (D : Scene) (i : Nat) (z : Point) :=
  z = D.pos (byte B.poles (2*i)) ∨ z = D.pos (byte B.poles (2*i+1))

def PoleLabels (B : Board) (D : Scene) :=
  ∀ i, B.eligible i = true → bit B.fixed i = false → (D.chain i).inner ≠ [] →
    RecordedPole B D i (D.chain i).a ∧ RecordedPole B D i (D.chain i).b

variable {B : Board} {D : Scene} {i x : Nat} {xs : List Nat} {G : Group} {C : Nat}

theorem has_iff : has xs i = true ↔ i ∈ xs := by
  simp [has,List.any_eq_true,Nat.beq_eq]

theorem nodup_of (ok : distinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons j js ih =>
    rw [distinct,Bool.and_eq_true] at ok
    refine List.nodup_cons.mpr ⟨?_,ih ok.2⟩
    intro h
    have no := ok.1
    rw [has_iff.mpr h] at no
    cases no

theorem incidence_iff : incidence B x i = true ↔ ∃ q, (layout B).site i q = x := by
  simp only [incidence,Bool.or_eq_true,Nat.beq_eq]
  constructor
  · rintro (e|e)
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩
  · rintro ⟨q,e⟩
    cases q
    · exact Or.inl e.symm
    · exact Or.inr e.symm

theorem degree_card (B : Board) (x : Nat) (nd : xs.Nodup) :
    (incident (layout B) xs.toFinset x).card =
      (xs.filter (incidence B x)).length := by
  have e : incident (layout B) xs.toFinset x = (xs.filter (incidence B x)).toFinset := by
    ext i
    simp only [incident,Finset.mem_filter,List.mem_toFinset,List.mem_filter,incidence_iff]
  rw [e,List.toFinset_card_of_nodup (nd.filter _)]

theorem load_count (B : Board) (g : Realization) (x : Nat) (edges : List Nat) :
    load B g x edges =
      (edges.filter fun j => Nat.beq (B.atEnd j (g.owner j)) x).length := by
  induction edges with
  | nil => rfl
  | cons j js ih =>
    rw [load,List.filter_cons,ih]
    by_cases h : Nat.beq (B.atEnd j (g.owner j)) x = true
    · rw [if_pos h,if_pos h,List.length_cons]
    · rw [if_neg h,if_neg h]

theorem load_eq (B : Board) (D : Scene) (x : Nat) (nd : xs.Nodup) :
    load B (reality B D) x xs = (received (layout B) D xs.toFinset x).card := by
  let f (j : Nat) := Nat.beq (B.atEnd j ((reality B D).owner j)) x
  have eq : received (layout B) D xs.toFinset x = (xs.filter f).toFinset := by
    ext i
    simp only [received,Finset.mem_filter,List.mem_toFinset,List.mem_filter,f,Nat.beq_eq]
    rfl
  rw [load_count,eq,List.toFinset_card_of_nodup (nd.filter f)]

theorem light_count (B : Board) (g : Realization) (edges sites : List Nat) :
    light B g edges sites =
      (sites.filter fun v => Nat.ble (load B g v edges) 1).length := by
  induction sites with
  | nil => rfl
  | cons v vs ih =>
    rw [light,List.filter_cons,ih]
    by_cases h : Nat.ble (load B g v edges) 1 = true
    · rw [if_pos h,if_pos h,List.length_cons]
    · rw [if_neg h,if_neg h,Nat.add_zero]

theorem light_eq (B : Board) (D : Scene) (ne : G.sides.Nodup) (nx : G.sites.Nodup) :
    light B (reality B D) G.sides G.sites =
      (lightSites (layout B) D G.sites.toFinset G.sides.toFinset).card := by
  let f (v : Nat) := Nat.ble (load B (reality B D) v G.sides) 1
  have eq : lightSites (layout B) D G.sites.toFinset G.sides.toFinset =
      (G.sites.filter f).toFinset := by
    ext v
    simp only [lightSites,Finset.mem_filter,List.mem_toFinset,List.mem_filter,f,
      Nat.ble_eq,load_eq B D v ne]
  rw [light_count,eq,List.toFinset_card_of_nodup (nx.filter f)]

theorem group_of (tags : PoleLabels B D)
    (ok : qualifies B G = true)
    (bad : ∀ i ∈ G.sides, Blocked B (reality B D) i) :
    G.sites.Nodup ∧ G.sides.Nodup ∧
      Cluster (layout B) D G.sites.toFinset G.sides.toFinset := by
  simp only [qualifies,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨nonempty,sites⟩,sides⟩,eachX⟩,eachE⟩ := ok
  have ne := nodup_of sides
  refine ⟨nodup_of sites,ne,?_,fun j hj => denied (bad j (List.mem_toFinset.mp hj)),?_,?_,?_⟩
  · have pos : G.sides ≠ [] := by
      intro eq
      rw [eq] at nonempty
      cases nonempty
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil G.sides pos
    exact ⟨e,List.mem_toFinset.mpr he⟩
  · intro j hj q
    have pair := (eachE j (List.mem_toFinset.mp hj)).2.1
    cases q
    · exact List.mem_toFinset.mpr (has_iff.mp pair.1)
    · exact List.mem_toFinset.mpr (has_iff.mp pair.2)
  · intro j hj expanded
    have mem := List.mem_toFinset.mp hj
    have ref := eachE j mem
    have clear : bit B.fixed j = false := Bool.eq_false_iff.mpr
      (fun yes => (denied (bad j mem)).2 (.inr ⟨yes,expanded⟩))
    have rule := ref.2.2
    rw [clear,Bool.false_or,Bool.and_eq_true] at rule
    have place (z : Point) (pole : RecordedPole B D j z) : z ∈ G.sites.toFinset.image D.pos := by
      rcases pole with rfl | rfl
      · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (has_iff.mp rule.1))
      · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (has_iff.mp rule.2))
    have tag := tags j ref.1 clear expanded
    exact ⟨place _ tag.1,place _ tag.2⟩
  · intro v hv
    rw [degree_card B v ne]
    exact Nat.le_of_ble_eq_true (eachX v (List.mem_toFinset.mp hv)).2

/-- There is no hypothesis about the existence or loads of extreme sites. -/
theorem extremes (h : Straight (layout B) D) (tags : PoleLabels B D) :
    Extremes B (reality B D) := by
  intro G ok bad
  obtain ⟨nx,ne,c⟩ := group_of tags ok bad
  constructor
  · intro v _
    rw [load_eq B D v ne]
    exact h.max_two c.blocked v
  · rw [light_eq B D ne nx]
    exact c.three_light h

theorem density (h : Straight (layout B) D) (tags : PoleLabels B D)
    (ok : qualifies B G = true)
    (bad : ∀ i ∈ G.sides, Blocked B (reality B D) i) :
    G.sides.length + 3 ≤ 2 * G.sites.length :=
  density_bound (extremes h tags) G ok bad

theorem from_cover (h : Straight (layout B) D)
    (tags : B.groups ≠ [] → PoleLabels B D)
    (result : ∀ g, Angles B g → Extra B g → Common B C g) : Selection B C D :=
  usable_row (result _ (angles h) (fun ne => extremes h (tags ne)))

theorem selection (h : Straight (layout B) D)
    (tags : B.groups ≠ [] → PoleLabels B D)
    (trace : Trace) (verified : check B C (seed B C) trace = true) : Selection B C D :=
  from_cover h tags (force_sound trace verified)

#print axioms group_of
#print axioms extremes
#print axioms density
#print axioms selection

end PlaneCharge.Interior
