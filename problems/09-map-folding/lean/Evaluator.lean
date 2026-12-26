import Interpret
import BoundaryTarget

namespace Morgan.Packed
open Indexed Uniform ThreeRows.Bounded.Bits

abbrev G := system Boundary.parser

theorem G_size (w : Word) : G.size w = last (columns w)+1 := rfl
theorem G_choices (w : Word) : G.choices w = 7*base (columns w)*base (columns w) := rfl

set_option maxRecDepth 5000 in
theorem G_enable (w : Word) (p a : Nat) :
    G.enable w p a = true ↔ (request w p a).guard = 1 := by
  have e : val ⟨w,p,a,0⟩ Boundary.rule.ok = (request w p a).guard :=
    congrArg Prod.fst (converted ⟨w,p,a,0⟩)
  change (val ⟨w,p,a,0⟩ Boundary.rule.ok == 1) = true ↔ _
  rw [beq_iff_eq,e]

set_option maxRecDepth 5000 in
theorem G_uses (w : Word) (p a i : Nat) :
    G.uses w p a i = true ↔ (request w p a).link i = 1 := by
  have e : val ⟨w,p,a,i⟩ Boundary.rule.links = (request w p a).link i :=
    congrArg Prod.snd (converted ⟨w,p,a,i⟩)
  change (val ⟨w,p,a,i⟩ Boundary.rule.links == 1) = true ↔ _
  rw [beq_iff_eq,e]

def Proof (w : Word) (i : Nat) :=
  ∃ u : Fin (G.size w), u.val = i ∧ Derives (rules G w) u

def Safe (w : Word) (C : Nat → Prop) (i : Nat) := i < G.size w → C i

theorem derivation_induction (w : Word) (C : Nat → Prop)
    (step : ∀ p a, a < 7*base (columns w)*base (columns w) →
      Rows (Safe w C) (request w p a) → C p) (i : Nat) (h : Proof w i) : C i := by
  obtain ⟨u,rfl,hu⟩ := h
  induction hu with
  | @node v r mem ok _ ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    refine step v a (List.mem_range.mp ha) ⟨(G_enable _ _ _).mp ok,?_⟩
    intro j t e
    exact ih ⟨j,e⟩ (List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨⟨j,e⟩,rfl⟩,(G_uses _ _ _ _).mpr t⟩)

theorem proof_step {w : Word} {p} (h : Proof w p) :
    ∃ a, a < 7*base (columns w)*base (columns w) ∧ Rows (Safe w (Proof w)) (request w p a) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨a,ha,ok,next⟩ := (Boundary.unfold_port G w u).mp hu
  refine ⟨a,ha,(G_enable _ _ _).mp ok,?_⟩
  intro i h e
  exact ⟨⟨i,e⟩,rfl,next ⟨i,e⟩ ((G_uses _ _ _ _).mpr h)⟩

theorem prove {w : Word} {p a} (le : p < G.size w)
    (small : a < 7*base (columns w)*base (columns w))
    (h : Rows (Safe w (Proof w)) (request w p a)) : Proof w p := by
  refine ⟨⟨p,le⟩,rfl,(Boundary.unfold_port G w _).mpr
    ⟨a,small,(G_enable w p a).mpr h.1,?_⟩⟩
  intro i t
  obtain ⟨j,eq,r⟩ := h.2 i ((G_uses w p a i).mp t) i.isLt
  rw [Fin.ext eq] at r
  exact r

theorem root (w : Word) : Boundary.marked w ↔ Proof w 0 := by
  constructor
  · exact fun h => ⟨⟨0,G.pos w⟩,rfl,h⟩
  rintro ⟨u,e,h⟩
  have t : u = ⟨0,G.pos w⟩ := Fin.ext e
  rw [t] at h
  exact h

end Morgan.Packed
