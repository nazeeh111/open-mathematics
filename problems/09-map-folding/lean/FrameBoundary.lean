import FramePaths

/-! Recover the Boundary observations from the grid edge predicates. -/

namespace ThreeRows.Frames
open Lift Transmission Shape Ports

variable {f : Program} {w : Stack} {i j t p : Nat} {right : Bool}

theorem cross_cut (ok : Valid f w) (hi : i < f.p) (d : Bool) :
    reading f w (outerGuard f d) i 20 < reading f w (outerGuard f d+1) i 0 := by
  rw [end_G,end_g]
  have arrow := Hinge.cut (outer_bound f d) hi (show 2 < 3 by decide)
  have sizes := outer_run f i d
  have val := ok.directs _ _ _ arrow
  simp only [B,F,widthAt,sizes.1.1,sizes.2.1] at val
  exact val

theorem path_cell (hi : i+1 < f.p) {x} (hx : x < 28) (right : Bool) :
    IsCell f (pathCell f right i x) := by
  apply point_cell <;> omega

theorem path_disjoint (ok : Valid f w) (hi : i+1 < f.p) (hj : j+1 < f.p)
    (ne : i ≠ j) (side : i%2 = j%2) {x y} (hx : x < 28) (hy : y < 28) (d : Bool) :
    w (pathCell f d i x) ≠ w (pathCell f d j y) := by
  intro eq
  have cells := ok.strict _ _ (path_cell hi hx d) (path_cell hj hy d) eq
  have name := congrArg Cell.i cells
  have proj (i x : Nat) : (pathCell f d i x).i = i+x/14 := by
    unfold pathCell point
    dsimp only
    split <;> rfl
  rw [proj,proj] at name
  omega

private theorem even_left {a b c d} (h : EvenPair (a,b) (c,d)) :
    EvenPair (b,a) (c,d) := by
  simp only [EvenPair,mix,parity,Bool.xor_false] at *
  rw [Bool.xor_comm]
  exact h

private theorem even_right {a b c d} (h : EvenPair (a,b) (c,d)) :
    EvenPair (a,b) (d,c) := by
  simp only [EvenPair,mix,parity,Bool.xor_false] at *
  rw [Bool.xor_comm (decide (a < d)), Bool.xor_comm (decide (b < d))]
  exact h

theorem on_pages (ok : Valid f w) {a b c d : Cell}
    (h : OnPage f a b p) (g : OnPage f c d p)
    (ac : w a ≠ w c) (ad : w a ≠ w d) (bc : w b ≠ w c) (bd : w b ≠ w d) :
    EvenPair (w a,w b) (w c,w d) := by
  have ordered {x y u v : Cell} (a : Hinge f x y p) (b : Hinge f u v p)
      (c₁ : w x ≠ w u) (c₂ : w x ≠ w v) (c₃ : w y ≠ w u) (c₄ : w y ≠ w v) :
      EvenPair (w x,w y) (w u,w v) :=
    (even_iff (ok.directs _ _ _ a) (ok.directs _ _ _ b) c₁ c₂ c₃ c₄).mpr
      ⟨ok.pages _ _ _ _ _ a b,ok.pages _ _ _ _ _ b a⟩
  rcases h with h|h <;> rcases g with g|g
  · exact ordered h g ac ad bc bd
  · exact even_right (ordered h g ad ac bd bc)
  · exact even_left (ordered h g bc bd ac ad)
  · exact even_left (even_right (ordered h g bd bc ad ac))

theorem separated (ok : Valid f w) (hi : i+1 < f.p) (hj : j+1 < f.p)
    (ne : i ≠ j) (side : i%2 = j%2) (hi' : (i%2 == 1) = !right)
    {s t : List Edge} (hs : ∀ e ∈ s, IsLink right p e)
    (ht : ∀ e ∈ t, IsLink right p e) :
    separate (s.map (ranks (w ∘ pathCell f right i)))
      (t.map (ranks (w ∘ pathCell f right j))) := by
  intro a ha b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
  have a := hs e he
  have b := ht g hg
  have hj' : (j%2 == 1) = !right := by rw [← side,hi']
  have diff := @path_disjoint f w i j ok hi hj ne side
  exact on_pages ok (contact hi hi' a) (contact hj hj' b)
    (diff a.1 b.1 right) (diff a.1 b.2.1 right)
    (diff a.2.1 b.1 right) (diff a.2.1 b.2.1 right)

theorem boundary (ok : Valid f w) : Boundary f (reading f w) := by
  constructor
  · intro u hu
    have a := cross_cut ok hu false
    have b := cross_cut ok hu true
    rw [show outerGuard f false = 0 by rfl] at a
    rw [show outerGuard f true = f.K by rfl] at b
    exact ⟨a,b⟩
  · intro i j hi hj ne side
    simp only [page_indices,path_rank]
    have e : (i%2 == 1) = !(!(i%2 == 1)) := by simp
    exact ⟨separated ok hi hj ne side e (links _).1 (links _).1,
      separated ok hi hj ne side e (links _).2 (links _).2⟩

end ThreeRows.Frames
