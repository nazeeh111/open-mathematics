import RowExtension
import EdgeLengths
import OppositeArches

namespace Morgan.Comb
open ThreeRows.Rectangles Arches

structure Raw (m : Sheet) (w : Layers) (flip : Bool) : Prop where
  distinct : ∀ a b, Inside m a → Inside m b → w a = w b → a = b
  inc : ∀ {a b p}, Edge m a b p → if flip then w b < w a else w a < w b
  same : ∀ {a b x y p}, Edge m a b p → Edge m x y p → Apart (w a) (w b) (w x) (w y)

theorem bounds (m : Sheet) (w : Layers) : ∃ k, ∀ a, Inside m a → w a < k := by
  let points := (List.range m.height).flatMap (fun r =>
    (List.range m.width).map fun c => Point.mk r c)
  obtain ⟨k,hk⟩ := Flow.bound points w
  refine ⟨k,?_⟩
  intro a ha
  exact hk _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr ha.1,
      List.mem_map.mpr ⟨_,List.mem_range.mpr ha.2,rfl⟩⟩)

theorem Raw.fold {m : Sheet} {w : Layers} {flip} (g : Raw m w flip) :
    Foldable m := by
  obtain ⟨k,h⟩ := bounds m w
  let f (a : Point) := if flip then k - w a else w a
  refine ⟨f,?_,?_,?_⟩
  · intro a b ha hb eq
    apply g.distinct _ _ ha hb
    have := h _ ha
    have := h _ hb
    unfold f at eq
    split at eq <;> omega
  · intro a b p ab
    obtain ⟨u,v⟩ := inside_edge ab
    have := h _ u
    have := h _ v
    have e := g.inc ab
    unfold f
    cases t : flip <;> simp only [t,Bool.false_eq_true,if_false,if_true] at e ⊢ <;> omega
  · intro a b x y p ab xy
    have rel := g.same ab xy
    unfold Apart inside at rel
    have := h _ (inside_edge ab).1
    have := h _ (inside_edge ab).2
    have := h _ (inside_edge xy).1
    have := h _ (inside_edge xy).2
    unfold f
    split <;> omega

end Morgan.Comb
