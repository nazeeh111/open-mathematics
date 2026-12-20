import HeightLanguage

namespace ThreeRows.Rectangles
open Bounded.Bits

def sampleWord : Word := #[false,false,false,false,false,true,false,false,false,true,false,false,true]

theorem failure : ¬ atHeight 2 sampleWord := by
  intro h
  obtain ⟨w,v⟩ := h.2.2.2
  let m := sheetAt 2 5 (labels sampleWord)
  change Valid m w at v
  have e01 : Edge m ⟨0,0⟩ ⟨0,1⟩ 0 :=
    Edge.across (m := m) (r := 0) (c := 0) (by decide) (by decide)
  have h01 := v.rises _ _ _ e01
  have e05 : Edge m ⟨0,0⟩ ⟨1,0⟩ 2 :=
    Edge.down (m := m) (r := 0) (c := 0) (by decide) (by decide)
  have h05 := v.rises _ _ _ e05
  have e21 : Edge m ⟨0,2⟩ ⟨0,1⟩ 1 :=
    Edge.across (m := m) (r := 0) (c := 1) (by decide) (by decide)
  have h21 := v.rises _ _ _ e21
  have e61 : Edge m ⟨1,1⟩ ⟨0,1⟩ 2 :=
    Edge.down (m := m) (r := 0) (c := 1) (by decide) (by decide)
  have h61 := v.rises _ _ _ e61
  have e23 : Edge m ⟨0,2⟩ ⟨0,3⟩ 0 :=
    Edge.across (m := m) (r := 0) (c := 2) (by decide) (by decide)
  have h23 := v.rises _ _ _ e23
  have e72 : Edge m ⟨1,2⟩ ⟨0,2⟩ 2 :=
    Edge.down (m := m) (r := 0) (c := 2) (by decide) (by decide)
  have h72 := v.rises _ _ _ e72
  have e43 : Edge m ⟨0,4⟩ ⟨0,3⟩ 1 :=
    Edge.across (m := m) (r := 0) (c := 3) (by decide) (by decide)
  have h43 := v.rises _ _ _ e43
  have e83 : Edge m ⟨1,3⟩ ⟨0,3⟩ 2 :=
    Edge.down (m := m) (r := 0) (c := 3) (by decide) (by decide)
  have h83 := v.rises _ _ _ e83
  have e49 : Edge m ⟨0,4⟩ ⟨1,4⟩ 2 :=
    Edge.down (m := m) (r := 0) (c := 4) (by decide) (by decide)
  have h49 := v.rises _ _ _ e49
  have e56 : Edge m ⟨1,0⟩ ⟨1,1⟩ 0 :=
    Edge.across (m := m) (r := 1) (c := 0) (by decide) (by decide)
  have h56 := v.rises _ _ _ e56
  have e67 : Edge m ⟨1,1⟩ ⟨1,2⟩ 1 :=
    Edge.across (m := m) (r := 1) (c := 1) (by decide) (by decide)
  have h67 := v.rises _ _ _ e67
  have e87 : Edge m ⟨1,3⟩ ⟨1,2⟩ 0 :=
    Edge.across (m := m) (r := 1) (c := 2) (by decide) (by decide)
  have h87 := v.rises _ _ _ e87
  have e98 : Edge m ⟨1,4⟩ ⟨1,3⟩ 1 :=
    Edge.across (m := m) (r := 1) (c := 3) (by decide) (by decide)
  have h98 := v.rises _ _ _ e98
  have x0583 := v.pages _ _ _ _ _ e05 e83
  have x4961 := v.pages _ _ _ _ _ e49 e61
  have x5687 := v.pages _ _ _ _ _ e56 e87
  have x6743 := v.pages _ _ _ _ _ e67 e43
  have x8701 := v.pages _ _ _ _ _ e87 e01
  have x9867 := v.pages _ _ _ _ _ e98 e67
  have d04 : w ⟨0,0⟩ ≠ w ⟨0,4⟩ := fun eq =>
    (by decide : ⟨0,0⟩ ≠ (⟨0,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d09 : w ⟨0,0⟩ ≠ w ⟨1,4⟩ := fun eq =>
    (by decide : ⟨0,0⟩ ≠ (⟨1,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d08 : w ⟨0,0⟩ ≠ w ⟨1,3⟩ := fun eq =>
    (by decide : ⟨0,0⟩ ≠ (⟨1,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d03 : w ⟨0,0⟩ ≠ w ⟨0,3⟩ := fun eq =>
    (by decide : ⟨0,0⟩ ≠ (⟨0,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d54 : w ⟨1,0⟩ ≠ w ⟨0,4⟩ := fun eq =>
    (by decide : ⟨1,0⟩ ≠ (⟨0,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d59 : w ⟨1,0⟩ ≠ w ⟨1,4⟩ := fun eq =>
    (by decide : ⟨1,0⟩ ≠ (⟨1,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d58 : w ⟨1,0⟩ ≠ w ⟨1,3⟩ := fun eq =>
    (by decide : ⟨1,0⟩ ≠ (⟨1,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d53 : w ⟨1,0⟩ ≠ w ⟨0,3⟩ := fun eq =>
    (by decide : ⟨1,0⟩ ≠ (⟨0,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d64 : w ⟨1,1⟩ ≠ w ⟨0,4⟩ := fun eq =>
    (by decide : ⟨1,1⟩ ≠ (⟨0,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d69 : w ⟨1,1⟩ ≠ w ⟨1,4⟩ := fun eq =>
    (by decide : ⟨1,1⟩ ≠ (⟨1,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d68 : w ⟨1,1⟩ ≠ w ⟨1,3⟩ := fun eq =>
    (by decide : ⟨1,1⟩ ≠ (⟨1,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d63 : w ⟨1,1⟩ ≠ w ⟨0,3⟩ := fun eq =>
    (by decide : ⟨1,1⟩ ≠ (⟨0,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d74 : w ⟨1,2⟩ ≠ w ⟨0,4⟩ := fun eq =>
    (by decide : ⟨1,2⟩ ≠ (⟨0,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d79 : w ⟨1,2⟩ ≠ w ⟨1,4⟩ := fun eq =>
    (by decide : ⟨1,2⟩ ≠ (⟨1,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d78 : w ⟨1,2⟩ ≠ w ⟨1,3⟩ := fun eq =>
    (by decide : ⟨1,2⟩ ≠ (⟨1,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d73 : w ⟨1,2⟩ ≠ w ⟨0,3⟩ := fun eq =>
    (by decide : ⟨1,2⟩ ≠ (⟨0,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d24 : w ⟨0,2⟩ ≠ w ⟨0,4⟩ := fun eq =>
    (by decide : ⟨0,2⟩ ≠ (⟨0,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d29 : w ⟨0,2⟩ ≠ w ⟨1,4⟩ := fun eq =>
    (by decide : ⟨0,2⟩ ≠ (⟨1,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d28 : w ⟨0,2⟩ ≠ w ⟨1,3⟩ := fun eq =>
    (by decide : ⟨0,2⟩ ≠ (⟨1,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d23 : w ⟨0,2⟩ ≠ w ⟨0,3⟩ := fun eq =>
    (by decide : ⟨0,2⟩ ≠ (⟨0,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d14 : w ⟨0,1⟩ ≠ w ⟨0,4⟩ := fun eq =>
    (by decide : ⟨0,1⟩ ≠ (⟨0,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d19 : w ⟨0,1⟩ ≠ w ⟨1,4⟩ := fun eq =>
    (by decide : ⟨0,1⟩ ≠ (⟨1,4⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d18 : w ⟨0,1⟩ ≠ w ⟨1,3⟩ := fun eq =>
    (by decide : ⟨0,1⟩ ≠ (⟨1,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  have d13 : w ⟨0,1⟩ ≠ w ⟨0,3⟩ := fun eq =>
    (by decide : ⟨0,1⟩ ≠ (⟨0,3⟩ : Point)) (v.unique _ _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ eq)
  omega

#print axioms failure
end ThreeRows.Rectangles
