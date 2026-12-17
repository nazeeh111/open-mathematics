import Chromatic

/-! The auxiliary enumeration hypotheses can be discharged from vertex
and edge listings. No decidable equality instance is required in the theorem. -/

namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section
variable {V E α : Type} {G : System V E}

private def distinct : List α → List α
  | [] => []
  | x :: t => if x ∈ distinct t then distinct t else x :: distinct t

private theorem member (x : α) (l : List α) : x ∈ distinct l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons y t ih =>
    by_cases h : y ∈ distinct t
    · rw [distinct,ite_eq_left h]
      rw [List.mem_cons,← ih]
      exact ⟨fun p => .inr p,fun q => q.elim (fun e => e.symm ▸ h) id⟩
    · simp [distinct,h,ih] at *

private theorem once (l : List α) : (distinct l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x t ih =>
    rw [distinct]
    split
    · exact ih
    · apply List.nodup_cons.mpr
      exact ⟨by assumption,ih⟩

private def writeBit (v : V) (b : Bool) (s : Chain V) : Chain V :=
  fun u => if u = v then b else s u

private def patterns : List V → List (Chain V)
  | [] => [zero]
  | v :: t => ((patterns t).map (writeBit v false)) ++ ((patterns t).map (writeBit v true))

private theorem extend (l : List V) (t : Chain V) :
    ∃ a ∈ patterns l, ∀ v ∈ l, a v = t v := by
  induction l with
  | nil => exact ⟨zero,by simp [patterns],by simp⟩
  | cons v l ih =>
    obtain ⟨a,i,h⟩ := ih
    refine ⟨writeBit v (t v) a,?_,?_⟩
    · rw [patterns,List.mem_append]
      cases t v
      · exact Or.inl (List.mem_map.mpr ⟨a,i,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨a,i,rfl⟩)
    · intro u hu
      by_cases c : u = v
      · simp [writeBit,c]
      · have a1 := (List.mem_cons.mp hu).resolve_left c
        simp [writeBit,c,h _ a1]

private theorem allPatterns {l : List V} (k : Listing l) (t : Chain V) :
    t ∈ patterns l := by
  obtain ⟨a,i,h⟩ := extend l t
  have eq : a = t := funext fun v => h v (k.all v)
  exact eq ▸ i

def masks (es : List E) : List (Chain E) := distinct (patterns es)

theorem listMasks {es : List E} (l : Listing es) : Listing (masks es) :=
  ⟨once _,fun x => (member _ _).mpr (allPatterns l x)⟩

def palettes (vs : List V) : List (Palette V) :=
  distinct ((patterns vs).flatMap (fun a => (patterns vs).map (fun b => (a,b))))

theorem complete {vs : List V} (k : Listing vs) : Listing (palettes vs) := by
  refine ⟨once _,?_⟩
  rintro ⟨a,b⟩
  exact (member _ _).mpr (List.mem_flatMap.mpr
    ⟨a,allPatterns k a,List.mem_map.mpr ⟨b,allPatterns k b,rfl⟩⟩)

theorem fromCount (g : G.Graph) {vs : List V} (k : Listing vs) (l : Listing G.edges)
    (e : E) (even : BitSum total G.edges = false) {T : List (Palette V)} (p : Listing T)
    (h : ¬ 9 ∣ chiFour G T) :
    G.CyclePartition (fun s => BitSum s G.edges) total := by
  have a := listMasks l
  have b : Listing (distinct (T.map (project l vs))) := by
    refine ⟨once _,?_⟩
    intro x
    obtain ⟨t,r⟩ := ontoLabels k l x
    exact (member _ _).mpr (List.mem_map.mpr ⟨t,p.all _,r⟩)
  exact chromatic g k l e even a p b h

/-- Standard proper four-colourings, counted without identifying
permutations of the colour names. -/
theorem fourColours (g : G.Graph) {vs : List V} (k : Listing vs)
    (l : Listing G.edges) (e : E) (even : G.edges.length % 2 = 0)
    (h : ¬ 9 ∣ chiFour G (palettes vs)) :
    G.CyclePartition (fun s => BitSum s G.edges) total := by
  have p : BitSum total G.edges = false := by
    rw [parityLength]
    have q (xs : List E) : xs.filter total = xs := by
      induction xs with
      | nil => rfl
      | cons x t ih =>
        rw [List.filter_cons,ih]
        rfl
    rw [weight,q]
    exact even
  exact fromCount g k l e p (complete k) h

end
end Quartic.Counting
