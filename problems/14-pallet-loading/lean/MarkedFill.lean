import MarkedReserve
import KernelQuick

/-! An explicit finite completion routine. The search tries the two
possible orientations at the first free cell. It may take exponential
time. Its specification is separated from its implementation. -/

namespace PalletLoading.Marked.Serial
open Lines

abbrev Shape := Waste.Word.Shape

/-- Sequential removal gives a disjoint cover of the exact free set. -/
inductive Tiling (a b : ℕ) : Cells → List Box → Prop where
  | done : Tiling a b ∅ []
  | put {s : Cells} {p : Box} {l : List Box} (shape : Shape a b p)
      (fit : p.cells ⊆ s) (rest : Tiling a b (s \ p.cells) l) : Tiling a b s (p::l)

variable {a b W H fuel n : ℕ} {s : Cells} {p : Box} {l : List Box}

theorem Tiling.uses (h : Tiling a b s l) (p : Box) (hp : p ∈ l) :
    Shape a b p ∧ p.cells ⊆ s := by
  induction h with
  | done => contradiction
  | put shape fit _ ih =>
    rcases List.mem_cons.mp hp with rfl|mem
    · exact ⟨shape,fit⟩
    · have e := ih mem
      exact ⟨e.1,e.2.trans Finset.sdiff_subset⟩

theorem Tiling.area (h : Tiling a b s l) :
    (l.map Samples.Weight).sum = s.card := by
  induction h with
  | done => simp
  | @put S p l _ fit _ ih =>
    rw [List.map_cons,List.sum_cons,ih,add_comm,Samples.Weight,← Box.size]
    exact Finset.card_sdiff_add_card_eq_card fit

theorem Tiling.pairwise (h : Tiling a b s l) (pa : 0 < a) (pb : 0 < b) :
    l.Pairwise Grids.Apart := by
  induction h with
  | done => exact .nil
  | @put S p l shape _ rest ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro q hq
    obtain ⟨other,inside⟩ := rest.uses q hq
    by_contra bad
    let z := (max p.x q.x,max p.y q.y)
    unfold Grids.Apart at bad
    have hp : 0 < p.w ∧ 0 < p.h := by rcases shape with h|h <;> omega
    have hq : 0 < q.w ∧ 0 < q.h := by rcases other with h|h <;> omega
    have member : z ∈ q.cells := by
      simp only [Box.cells,Box.xs,Box.ys,Finset.mem_product,axis_mem,z]
      omega
    apply (Finset.mem_sdiff.mp (inside member)).2
    simp only [Box.cells,Box.xs,Box.ys,Finset.mem_product,axis_mem,z]
    omega

theorem Tiling.output (h : Tiling a b s l) (pa : 0 < a) (pb : 0 < b)
    (area : n*(a*b) ≤ s.card) (sub : s ⊆ (board W H).cells) :
    checkOutput W H a b n l = true := by
  unfold checkOutput
  simp only [decide_eq_true_eq]
  refine ⟨pa,pb,?_,?_,h.pairwise pa pb,h.area.symm ▸ area⟩
  · intro q mem
    rcases (h.uses q mem).1 with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨u.symm.dvd,v.symm.dvd⟩
    · exact Or.inr ⟨u.symm.dvd,v.symm.dvd⟩
  · intro q mem
    obtain ⟨shape,inside⟩ := h.uses q mem
    have pos : 0 < q.w ∧ 0 < q.h := by rcases shape with e|e <;> omega
    have corner : (q.x+q.w-1,q.y+q.h-1) ∈ q.cells := by
      simp only [Box.cells,Box.xs,Box.ys,Finset.mem_product,axis_mem]
      omega
    have atTop := sub (inside corner)
    simp only [Box.cells,Box.xs,Box.ys,Finset.mem_product,axis_mem,board] at atTop
    unfold Grids.Within
    omega

/-- Existence of an exact tiling as an indexed disjoint family.
This allows gaps in the index set when some tiles were reserved. -/
def Solvable (a b : ℕ) (s : Cells) : Prop :=
  ∃ n : ℕ, ∃ T : Fin n → Box, ∃ I : Finset (Fin n),
    (∀ i ∈ I, Shape a b (T i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i).cells (T j).cells) ∧
    ∀ z, z ∈ s ↔ ∃ i ∈ I, z ∈ (T i).cells

private theorem remove_allowed (h : Solvable a b s) (positive : s.Nonempty) :
    ∃ p : Box, (Waste.Word.tile a b (Waste.Word.first s positive) .wide = p ∨
      Waste.Word.tile a b (Waste.Word.first s positive) .tall = p) ∧
        p.cells ⊆ s ∧ (s \ p.cells).card < s.card ∧ Solvable a b (s \ p.cells) := by
  obtain ⟨n,T,I,shapes,sep,all⟩ := h
  obtain ⟨i,hi,contains⟩ := (all _).mp (Waste.Word.first_mem positive)
  have sub : (T i).cells ⊆ s := fun z hz => (all z).mpr ⟨i,hi,hz⟩
  have base := Waste.Word.corner positive sub contains
  refine ⟨T i,?_,sub,?_,n,T,I.erase i,?_,?_,?_⟩
  · have dims := shapes i hi
    rcases e : T i with ⟨x,y,u,v⟩
    rw [e] at base dims
    simp only [Shape,Waste.Word.Shape] at dims
    rcases dims with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact Or.inr (by simp [Waste.Word.tile,base.1,base.2,ha,hb])
    · exact Or.inl (by simp [Waste.Word.tile,base.1,base.2,ha,hb])
  · apply Finset.card_lt_card
    refine ⟨Finset.sdiff_subset,fun bad => ?_⟩
    exact (Finset.mem_sdiff.mp (bad (Waste.Word.first_mem positive))).2 contains
  · exact fun j hj => shapes j (Finset.mem_erase.mp hj).2
  · exact fun j hj k hk => sep j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2
  · intro z
    rw [Finset.mem_sdiff,all]
    constructor
    · rintro ⟨⟨j,hj,hz⟩,no⟩
      exact ⟨j,Finset.mem_erase.mpr ⟨by intro eq;subst j;exact no hz,hj⟩,hz⟩
    · rintro ⟨j,hj,hz⟩
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      exact ⟨⟨j,mem,hz⟩,Finset.disjoint_left.mp (sep j mem i hi ne) hz⟩

/-- Test one orientation against the current free set. -/
def tryOne (s : Cells) (p : Box) (next : Cells → Option (List Box)) : Option (List Box) :=
  let rest := Waste.Quick.remove s p
  if rest.card + p.w*p.h = s.card then (next rest).map (p :: ·) else none

private theorem tryOne_eq (s : Cells) (p : Box) (next : Cells → Option (List Box)) :
    tryOne s p next = if p.cells ⊆ s then (next (s \ p.cells)).map (p :: ·) else none := by
  unfold tryOne
  dsimp only
  rw [if_congr (Waste.Quick.space s p) rfl rfl,Waste.Quick.remove_eq]

def search (a b : ℕ) : ℕ → Cells → Option (List Box)
  | 0,s => if s = ∅ then some [] else none
  | m+1,s =>
    if pos : s.Nonempty then
      let z := Waste.Quick.next s pos
      (tryOne s (Waste.Word.tile a b z .wide) (search a b m)).orElse
        (fun _ => tryOne s (Waste.Word.tile a b z .tall) (search a b m))
    else some []

private theorem step_good (z : ℕ × ℕ) :
    Shape a b (Waste.Word.tile a b z .wide) ∧ Shape a b (Waste.Word.tile a b z .tall) :=
  ⟨Or.inr ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem try_sound {next : Cells → Option (List Box)}
    (shape : Shape a b p) (ok : tryOne s p next = some l)
    (ih : ∀ {t : Cells} {r : List Box}, next t = some r → Tiling a b t r) :
    Tiling a b s l := by
  rw [tryOne_eq] at ok
  split at ok
  next fit =>
    cases sub : next (s \ p.cells) with
    | none => simp [sub] at ok
    | some r =>
      have eq : p::r=l := by simpa [sub] using ok
      exact eq ▸ Tiling.put shape fit (ih sub)
  next => contradiction

theorem search_sound (ok : search a b fuel s = some l) : Tiling a b s l := by
  induction fuel generalizing s l with
  | zero =>
    rw [search] at ok
    split at ok
    next e => subst s; cases ok; exact .done
    next => contradiction
  | succ m ih =>
    rw [search] at ok
    split at ok
    next pos =>
      dsimp only at ok
      let z := Waste.Quick.next s pos
      cases e : tryOne s (Waste.Word.tile a b z .wide) (search a b m) with
      | none =>
        rw [e] at ok
        exact try_sound (step_good _).2 ok (fun h => ih h)
      | some v =>
        rw [e] at ok
        have same : v = l := Option.some.inj ok
        subst l
        exact try_sound (step_good _).1 e (fun h => ih h)
    next no =>
      have emp := Finset.not_nonempty_iff_eq_empty.mp no
      subst s
      cases ok
      exact .done

theorem search_complete (sol : Solvable a b s) (lim : s.card ≤ fuel) :
    ∃ l, search a b fuel s = some l := by
  induction fuel generalizing s with
  | zero =>
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero lim)
    exact ⟨[],by simp [search,e]⟩
  | succ m ih =>
    rw [search]
    split
    next pos =>
      obtain ⟨p,which,sub,less,rest⟩ := remove_allowed sol pos
      obtain ⟨l,yes⟩ := ih rest (by omega)
      dsimp only
      rw [Waste.Quick.next_eq]
      have works : tryOne s p (search a b m) = some (p::l) := by
        rw [tryOne_eq,if_pos sub,yes]
        rfl
      rcases which with e|e
      · rw [e,works]
        exact ⟨_,rfl⟩
      · rw [e,works]
        cases tryOne s (Waste.Word.tile a b (Waste.Word.first s pos) .wide)
          (search a b m) <;> exact ⟨_,rfl⟩
    next => exact ⟨_,rfl⟩

def solve (a b : ℕ) (s : Cells) := search a b s.card s

theorem solve_spec (sol : Solvable a b s) : ∃ l, solve a b s = some l ∧ Tiling a b s l := by
  obtain ⟨l,hl⟩ := search_complete sol le_rfl
  exact ⟨l,hl,search_sound hl⟩

end PalletLoading.Marked.Serial
