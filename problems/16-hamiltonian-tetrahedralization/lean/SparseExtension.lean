import Lean

/-!
Induced forests extending a prescribed coloring of a dense subgraph of
a (2,2)-sparse graph.  The triangular rim is one such starting subgraph.
The statements concern finite sets of vertices represented by duplicate-free
lists.  The forest condition is 1-degeneracy in each color.
-/
namespace SparseExtension

structure Graph where
  link : Nat → Nat → Bool
  symm : ∀ x y, link x y = link y x
  simple : ∀ x, link x x = false

variable (g : Graph)

def degree (x : Nat) (ys : List Nat) := (ys.filter (g.link x)).length

def incidences : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, ys => degree g x ys + incidences xs ys

def Sparse (vs : List Nat) :=
  ∀ xs : List Nat, xs ⊆ vs → xs.Nodup → xs ≠ [] →
    incidences g xs xs + 4 ≤ 4 * xs.length

def Dense (xs : List Nat) :=
  4 * xs.length ≤ incidences g xs xs + 6

def Forests (vs : List Nat) (c : Nat → Bool) :=
  ∀ S : Nat → Prop, (∀ x, S x → x ∈ vs) → (∃ x, S x) →
    ∃ x, S x ∧ ∀ y z, S y → S z → g.link x y → g.link x z →
      c y = c x → c z = c x → y = z

theorem acrossAdd (xs ys zs : List Nat) :
    incidences g xs (ys ++ zs) = incidences g xs ys + incidences g xs zs := by
  induction xs with
  | nil => simp [incidences]
  | cons a xs ih =>
    simp only [incidences, ih, degree, List.filter_append, List.length_append]
    omega

theorem acrossSym (xs ys : List Nat) :
    incidences g xs ys = incidences g ys xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b ys ih => simpa [incidences, degree] using ih
  | cons a xs ih =>
    have h : degree g a ys = incidences g ys [a] := by
      clear ih
      induction ys with
      | nil => rfl
      | cons b ys h =>
        simp only [incidences, degree, List.filter_cons, g.symm b a] at *
        cases hab : g.link a b <;> simp [hab] at * <;> omega
    rw [incidences, h, ih, ← acrossAdd]
    rfl

theorem split (xs ys : List Nat) :
    incidences g (xs ++ ys) (xs ++ ys) =
      incidences g xs xs + 2 * incidences g ys xs + incidences g ys ys := by
  have add (a b c : List Nat) :
      incidences g (a++b) c = incidences g a c + incidences g b c := by
    rw [acrossSym, acrossAdd, acrossSym g c a, acrossSym g c b]
  rw [add, acrossAdd, acrossAdd, acrossSym g xs ys]
  omega

theorem lower (xs ys : List Nat) (h : ∀ x ∈ xs, 4 ≤ degree g x ys) :
    4 * xs.length ≤ incidences g xs ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have hh := h a (by simp)
    rw [List.length_cons, incidences]
    omega

theorem lowVertex (base rest : List Nat) (d : Dense g base)
    (nd : (base++rest).Nodup) (s : Sparse g (base++rest)) (nr : rest ≠ []) :
    ∃ x ∈ rest, degree g x (base++rest) ≤ 3 := by
  have tailnd : rest.Nodup := by
    have aux : ∀ a : List Nat, (a ++ rest).Nodup → rest.Nodup := by
      intro a
      induction a with
      | nil => exact id
      | cons b as ih => exact fun h => ih (List.nodup_cons.mp h).2
    exact aux _ nd
  have t := s rest (fun _ h => List.mem_append.mpr (Or.inr h)) tailnd nr
  have u := s _ (List.Subset.refl _) nd (by simp [nr])
  rw [split, List.length_append] at u
  unfold Dense at d
  apply Classical.byContradiction
  intro h
  have z := lower g rest (base++rest) (by
    intro x hx
    have k : ¬ degree g x (base++rest) ≤ 3 := fun le => h ⟨x,hx,le⟩
    omega)
  rw [acrossAdd] at z
  omega

def friends (c : Nat → Bool) (b : Bool) (x : Nat) (vs : List Nat) :=
  vs.filter fun y => g.link x y && (c y == b)

theorem divide (c : Nat → Bool) (x : Nat) (vs : List Nat) :
    (friends g c false x vs).length + (friends g c true x vs).length = degree g x vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    unfold friends degree at *
    simp at ih
    cases h : g.link x a <;> cases k : c a <;>
      simp [List.filter_cons, h, k] <;> omega

theorem unique_of_small (xs : List Nat) (len : xs.length ≤ 1)
    (y z : Nat) (hy : y ∈ xs) (hz : z ∈ xs) : y = z := by
  cases xs with
  | nil => simp at hy
  | cons a t =>
    cases t with
    | nil => simp at hy hz; exact hy.trans hz.symm
    | cons => simp at len

theorem extendOne (base rest : List Nat) (c : Nat → Bool)
    (x : Nat) (away : x ∉ base) (h : Forests g (base ++ rest.erase x) c)
    (small : degree g x (base++rest) ≤ 3) :
    ∃ c' : Nat → Bool, (∀ y ∈ base, c' y = c y) ∧ Forests g (base++rest) c' := by
  have div := divide g c x (base++rest)
  have bc : ∃ b, (friends g c b x (base++rest)).length ≤ 1 := by
    by_cases hw : (friends g c true x (base++rest)).length ≤ 1
    · exact ⟨true, hw⟩
    · exact ⟨false, by omega⟩
  obtain ⟨b,hb⟩ := bc
  let c' := fun y => if y = x then b else c y
  have same (y : Nat) (ne : y ≠ x) : c' y = c y := if_neg ne
  refine ⟨c', fun y hy => same y (fun e => away (e ▸ hy)), ?_⟩
  intro S inside pos
  by_cases present : S x
  · refine ⟨x, present, ?_⟩
    have mem (y : Nat) (hy : S y) (e : g.link x y) (col : c' y = c' x) :
        y ∈ friends g c b x (base++rest) := by
      have ne : y ≠ x := by
        intro he
        subst y
        simp [g.simple] at e
      rw [same y ne] at col
      have hx : c' x = b := if_pos rfl
      rw [hx] at col
      exact List.mem_filter.mpr ⟨inside y hy, by simp [e, col]⟩
    intro y z hy hz ey ez cy cz
    exact unique_of_small _ hb y z (mem y hy ey cy) (mem z hz ez cz)
  · have ne (y : Nat) (hy : S y) : y ≠ x := fun e => present (e ▸ hy)
    have inrest (y : Nat) (hy : S y) : y ∈ base++rest.erase x := by
      rw [List.mem_append, List.mem_erase_of_ne (ne y hy)]
      exact List.mem_append.mp (inside y hy)
    obtain ⟨a,ha,leaf⟩ := h S inrest pos
    refine ⟨a,ha,?_⟩
    intro y z hy hz ey ez cy cz
    rw [same y (ne y hy), same a (ne a ha)] at cy
    rw [same z (ne z hz), same a (ne a ha)] at cz
    exact leaf y z hy hz ey ez cy cz

theorem extension (base rest : List Nat) (d : Dense g base)
    (nd : (base++rest).Nodup) (s : Sparse g (base++rest))
    (c : Nat → Bool) (hc : Forests g base c) :
    ∃ f : Nat → Bool, (∀ y ∈ base, f y = c y) ∧ Forests g (base++rest) f := by
  by_cases nr : rest = []
  · subst rest
    exact ⟨c, fun _ _ => rfl, by simpa using hc⟩
  obtain ⟨x,hx,sm⟩ := lowVertex g base rest d nd s nr
  have hsub : (base ++ rest.erase x).Sublist (base++rest) :=
    List.Sublist.append (List.Sublist.refl _) List.erase_sublist
  have less : Sparse g (base ++ rest.erase x) := by
    intro ys hy
    exact s ys (fun _ hm => hsub.subset (hy hm))
  have away : x ∉ base := by
    have no := nd.not_mem_erase (a:=x)
    intro h
    rw [List.erase_append_left rest h] at no
    exact no (List.mem_append.mpr (Or.inr hx))
  obtain ⟨f,same,forests⟩ := extension base (rest.erase x) d (nd.sublist hsub) less c hc
  obtain ⟨f',same',forests'⟩ := extendOne g base rest f x away forests sm
  exact ⟨f', fun y hy => (same' y hy).trans (same y hy), forests'⟩
termination_by rest.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  have : rest.length > 0 := by cases rest <;> simp_all
  omega

/-- A nonconstant prescribed coloring on the three corners of a triangle.
Reorder the corners so a and b differ in color. -/
theorem triangle (a b d : Nat) (rest : List Nat)
    (ab : g.link a b) (bd : g.link b d) (da : g.link d a)
    (nd : ([a,b,d]++rest).Nodup) (s : Sparse g ([a,b,d]++rest))
    (c : Nat → Bool) (two : c a ≠ c b) :
    ∃ f : Nat → Bool, (∀ y ∈ [a,b,d], f y = c y) ∧ Forests g ([a,b,d]++rest) f := by
  have ba := (g.symm b a).trans ab
  have db := (g.symm d b).trans bd
  have ad := (g.symm a d).trans da
  have dense : Dense g [a,b,d] := by
    simp [Dense, incidences, degree, g.simple, ab, ba, bd, db, da, ad]
  apply extension g [a,b,d] rest dense nd s c
  rintro S inside ⟨x,hx⟩
  refine ⟨x,hx,?_⟩
  intro y z hy hz xy xz cy cz
  have h1 := inside x hx
  have h2 := inside y hy
  have h3 := inside z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2 h3
  rcases h1 with e|e|e <;> rcases h2 with f|f|f <;> rcases h3 with k|k|k <;>
    subst x <;> subst y <;> subst z <;>
    first
    | rfl
    | exact False.elim (Bool.false_ne_true ((g.simple _).symm.trans xy))
    | exact False.elim (Bool.false_ne_true ((g.simple _).symm.trans xz))
    | exact False.elim (two cy)
    | exact False.elim (two cy.symm)
    | exact False.elim (two cz)
    | exact False.elim (two cz.symm)
    | exact False.elim (two (cy.trans cz.symm))
    | exact False.elim (two (cz.trans cy.symm))

#print axioms triangle
#print axioms lowVertex
#print axioms extendOne
#print axioms extension

end SparseExtension
