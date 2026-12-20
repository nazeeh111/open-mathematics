import Duality

/-!
A split is stated using only vanishing on two kernels. This file
constructs disjoint representing vectors and applies the layer and
simple-cycle theorems in the four-incidence system.
-/

namespace Quartic.System
open Classical
noncomputable section
variable {V E : Type} {G : System V E} {vs : List V}
variable {h : Chain E → Bool}

def Split (G : System V E) (p : V → Bool) (h : Chain E → Bool) : Prop :=
  ∀ b : Bool, ∀ x, G.Even x → (∀ v, p v = b → G.atSite x v = (false,false)) →
    h x = false

private theorem flipBits (xs : List V) (f g : V → Bool) :
    BitSum (fun v => f v ^^ g v) xs = (BitSum f xs ^^ BitSum g xs) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [BitSum,BitSum,BitSum,ih]
    exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))
      by decide) _ _ _ _

private theorem siteParts (G : System V E) (v : V) (x y : Chain E) :
    G.atSite (plus x y) v = ((G.atSite x v).1 ^^ (G.atSite y v).1,
                            (G.atSite x v).2 ^^ (G.atSite y v).2) := by
  have s : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by decide
  exact Prod.ext (s _ _ _ _) (s _ _ _ _)

private theorem represent (list : Listing vs) (p : V → Bool)
    (lin : AdditiveOn G.Even h)
    (van : ∀ x, G.Even x → (∀ v, p v = true → G.atSite x v = (false,false)) →
        h x = false) :
    ∃ z : V → Bool × Bool, ∀ x, G.Even x →
      h x = BitSum (fun v => p v && wedge (z v) (G.atSite x v)) vs := by
  let f := fun v x => p v && (G.atSite x v).1
  let g := fun v x => p v && (G.atSite x v).2
  have linF (v : V) : AdditiveOn G.Even (f v) := by
    intro x y _ _
    simp only [f,siteParts]
    exact (show ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) by decide) _ _ _
  let K := fun x => G.Even x ∧ ∀ v ∈ vs, f v x = false
  have linG (v : V) : AdditiveOn K (g v) := by
    intro x y _ _
    simp only [g,siteParts]
    exact (show ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) by decide) _ _ _
  have closed : ∀ x y, K x → K y → K (plus x y) := by
    intro x y hx hy
    refine ⟨G.plusEven hx.1 hy.1,fun v hv => ?_⟩
    rw [linF v x y hx.1 hy.1,hx.2 v hv,hy.2 v hv]
    rfl
  obtain ⟨c,hc⟩ := annihilator K closed vs list.once g linG h
    (fun x y ex ey => lin x y ex.1 ey.1) (by
      intro x hx hzero
      refine van x hx.1 (fun v pv => ?_)
      have h1 := hx.2 v (list.all v)
      have h2 := hzero v (list.all v)
      exact Prod.ext (by simpa [f,pv] using h1) (by simpa [g,pv] using h2))
  let rem := fun x => h x ^^ BitSum (fun v => c v && g v x) vs
  have linear : AdditiveOn G.Even rem := by
    intro x y hx hy
    have e : (fun v => c v && g v (plus x y)) =
        (fun v => (c v && g v x) ^^ (c v && g v y)) := by
      funext v
      simp only [g,siteParts]
      exact (show ∀ a b d e : Bool, (a && (b && (d ^^ e))) =
        ((a && (b && d)) ^^ (a && (b && e))) by decide) _ _ _ _
    unfold rem
    rw [lin x y hx hy,e,flipBits vs (fun v => c v && g v x) (fun v => c v && g v y)]
    exact (show ∀ a b d e : Bool, (a ^^ b ^^ (d ^^ e)) = (a ^^ d ^^ (b ^^ e))
      by decide) _ _ _ _
  obtain ⟨b,hb⟩ := annihilator G.Even (fun _ _ => G.plusEven) vs list.once f linF
    rem linear (fun x hx hz => by simp only [rem,hc x ⟨hx,hz⟩,Bool.xor_self])
  refine ⟨fun v => (c v,b v),fun x ex => ?_⟩
  have eq : (fun v => p v && wedge (c v,b v) (G.atSite x v)) =
      (fun v => (c v && g v x) ^^ (b v && f v x)) := by
    funext v
    exact (show ∀ a b c d e : Bool, (a && wedge (b,c) (d,e)) =
      ((b && (a && e)) ^^ (c && (a && d))) by decide) _ _ _ _ _
  rw [eq,flipBits vs (fun v => c v && g v x) (fun v => b v && f v x), ← hb x ex]
  exact (show ∀ a b : Bool, a = (b ^^ (a ^^ b)) by decide) _ _

theorem splitSpans (list : Listing vs) {p : V → Bool} (lin : AdditiveOn G.Even h)
    (split : G.Split p h) : G.TwoSpans vs h := by
  obtain ⟨a,ha⟩ := represent list p lin (split true)
  obtain ⟨b,hb⟩ := represent list (fun v => !(p v)) lin (by
    intro x ex nil
    exact split false x ex (fun v e => nil v (by simp [e])))
  let z := fun v => if p v then a v else b v
  refine ⟨p,z,fun x ex => ?_⟩
  have ef : (fun v => p v && wedge (z v) (G.atSite x v)) =
      (fun v => p v && wedge (a v) (G.atSite x v)) := by
    funext v
    cases e : p v <;> simp [z,e]
  have eg : (fun v => !p v && wedge (z v) (G.atSite x v)) =
      (fun v => !p v && wedge (b v) (G.atSite x v)) := by
    funext v
    cases e : p v <;> simp [z,e]
  rw [ef,eg]
  exact ⟨ha x ex,hb x ex⟩

theorem layersOfSplit (list : Listing vs) (graph : G.Graph)
    {p : V → Bool} (lin : AdditiveOn G.Even h) (split : G.Split p h) :
    G.TwoLayers h :=
  spansGiveLayers list graph (splitSpans list lin split)

theorem cyclesOfSplit (list : Listing vs) (graph : G.Graph)
    {p : V → Bool} (lin : AdditiveOn G.Even h) (split : G.Split p h) :
    G.CyclePartition h total :=
  disjointDecomposition list graph (splitSpans list lin split)

end
end Quartic.System
