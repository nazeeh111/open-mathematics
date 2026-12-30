import PanelRuns
import Six

/-! The six assignments as physical surface maps, sharing one list of
    distinct paper cells. The grid topology and the exclusion of further
    cuboids are verified separately. -/
namespace Nets.Certificate.Six

def targets : List (Nat × Nat) :=
  [(5,566),(8,377),(13,242),(17,188),(26,125),(41,80)]

def fits (p : Nat × Nat) :=
  ∃ c : Chart, (1<c.a ∧ 1<c.b) ∧
    (min c.a c.b - 1, max c.a c.b - 1)=p ∧ SheetMap c paper

theorem six_panels :
    (cells paper).length=6802 ∧ (cells paper).Nodup ∧
    targets.length=6 ∧ targets.Nodup ∧ ∀ p∈targets, fits p := by
  refine ⟨(cells_length paper).trans area,
    (physical (by decide) (by decide) box1).1,by decide,by decide,?_⟩
  intro p hp
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨c4,by decide,by decide,sheet_map (by decide) (by decide) box4⟩
  · exact ⟨c5,by decide,by decide,sheet_map (by decide) (by decide) box5⟩
  · exact ⟨c6,by decide,by decide,sheet_map (by decide) (by decide) box6⟩
  · exact ⟨c3,by decide,by decide,sheet_map (by decide) (by decide) box3⟩
  · exact ⟨c2,by decide,by decide,sheet_map (by decide) (by decide) box2⟩
  · exact ⟨c1,by decide,by decide,sheet_map (by decide) (by decide) box1⟩

#print axioms six_panels
end Nets.Certificate.Six
