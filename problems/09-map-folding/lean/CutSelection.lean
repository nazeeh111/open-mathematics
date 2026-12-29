import CutList

/-! A matching on a nonempty closed set of steps suffices in a shortest counterexample. Gaps are filled independently, with every selected pair evaluated in the original word. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {x y : Nat} {v : List Nat}

theorem CutClosed.fill (h : r.CutClosed A) (d : r.Residual) (has : ∃ i, A i)
    (l : x≤y) (u : y≤r.len) (e : r.SupportedAt A x) (f : r.SupportedAt A y)
    (w : r.Selection v) (eq : chosen A x y = v) : r.SegmentSupport x y := by
  generalize m : v.length = n
  induction n using Nat.strongRecOn generalizing x y v with
  | ind n ih =>
    cases v with
    | nil =>
      apply e.block d f l u _ (chosen.absent eq)
      obtain ⟨i,a⟩ := has
      have t := (h i a).1.within
      exact Nat.lt_of_not_ge fun q => chosen.absent eq i (by omega) (by omega) a
    | cons i v =>
      obtain ⟨a,b,g,p,q⟩ := chosen.split (v:=[]) (i:=i) (w:=v) eq
      obtain ⟨s,h1,h2⟩ := h i g
      have first := e.block d h1 a (by omega) (by omega) (chosen.absent p)
      simp only [List.length_cons] at m
      rcases w.first with ⟨z,t⟩|⟨j,v',w',rfl,z,t,o⟩
      · exact first.join ((SegmentSupport.loose (fun _ => z)).join
          (ih v.length (by omega) b u h2 f t q rfl) (Nat.le_succ _) b) a (by omega)
      obtain ⟨a',b',g',p',q'⟩ := chosen.split q
      obtain ⟨s',h3,h4⟩ := h j g'
      simp only [List.length_append,List.length_cons] at m
      have middle := ih v'.length (by omega) a' (by omega) h2 h3 t p' rfl
      have tail := ih w'.length (by omega) b' u h4 f o q' rfl
      rw [OrderedEnds,Nat.min_eq_left (show i≤j by omega),
        Nat.max_eq_right (show i≤j by omega)] at z
      exact first.join ((z.apply a' s.pulse s'.pulse middle).join tail (by omega) b')
        a (by omega)

theorem Residual.no_selection (d : r.Residual) (h : r.CutClosed A) (has : ∃ i, A i) :
    ¬r.Selection (chosen A 0 r.len) := by
  intro w
  exact d.no_segments (h.fill d has (Nat.zero_le _) (Nat.le_refl _) (.start _ _) (.finish _ _) w rfl)

#print axioms Residual.no_selection

end Morgan.Bank.Road
