import RankThreshold

/-! Zero covering at a rank threshold forces the neighboring column to meet that threshold on its lower side. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

theorem LevelFree.count (h : r.LevelFree z) (c : r.Core) : r.rowCount true z = r.rowCount false z := by
  have e := h _ (show r.len-1<r.len by have := c.bound;omega) c.ends.2
  rw [Nat.sub_add_cancel c.ends.1] at e
  unfold coverage at e
  rw [inside_diff] at e
  unfold rowCount
  omega

theorem lid_base (r : Road) (k : Nat) : r.lid k+r.base k=1 := by
  unfold lid base
  split <;> rfl

theorem LevelFree.side (h : r.LevelFree z) (c : r.Core) (u : 0<k) (v : k<r.len)
    (s : r.Beside z k a) : r.LowerEmpty k := by
  rcases cover_sides r k z with e|e
  · apply False.elim
    apply c.nonempty u v
    intro i m p
    have t := h i m p
    rw [s.prefix c.good u v m,insideSum,e] at t
    unfold traceAt
    omega
  intro i m p
  have t := h i m p
  rw [s.prefix c.good u v m,insideSum,e] at t
  have := lid_base r k
  unfold traceAt
  split <;> split at t <;> omega

theorem LowerEmpty.density (h : r.LowerEmpty k) (c : r.Core) (v : k<r.len) :
    r.lowerDensity k=0 := by
  have t := h _ (show r.len-1<r.len by have := c.bound;omega) c.ends.2
  rw [traceAt,Nat.sub_add_cancel c.ends.1,if_pos (by omega)] at t
  have := lid_base r k
  unfold lowerDensity insideSum
  omega

theorem LowerEmpty.rows (h : r.LowerEmpty k) (c : r.Core) (u : 0<k) (v : k<r.len) :
    r.oppositeCount k false = r.oppositeCount k true := by
  obtain ⟨j,l,p,w⟩ := previous r u c.first
  have e := w.symm.carry c u v (by omega) (by omega) h
  rw [← w.move_count c (by omega) (by omega) false,← w.move_count c (by omega) (by omega) true]
  have t := (c.density (by omega) p).trans (e.density c (by omega))
  omega

theorem LowerEmpty.left (h : r.LowerEmpty k) (c : r.Core) (u : 0<k)
    (v : k<r.len) (q : r.dir k=true) : r.LevelFree (r.lo k) := by
  have w : r.coverage (r.lo k) k=0 := by
    simp [coverage,rowTerm,bit,show ¬r.wall k true < r.lo k from
      Nat.not_lt_of_le (Nat.min_le_right _ _),show ¬r.wall k false < r.lo k from
        Nat.not_lt_of_le (Nat.min_le_left _ _)]
  have b : ∃ a, r.Beside (r.lo k) k a := by
    rw [lo,Nat.min_def]
    split <;> exact ⟨_,Beside.at_wall _ _ _⟩
  obtain ⟨a,s⟩ := b
  intro i l p
  rw [s.prefix c.good u v l,insideSum,w]
  have t := h i l p
  simp only [traceAt,lid,q,if_true] at t
  simp only [ite_self,Int.add_zero]
  split at t <;> omega

theorem LevelFree.row (h : r.LevelFree z) (c : r.Core) (s : r.Beside z k a)
    (u : 0<k) (v : k<r.len) : r.rowCount false z=r.oppositeCount k false := by
  have d := (h.side c u v s).rows c u v
  cases a
  · exact (h.count c).symm.trans (s.stable c.ends.1)
  exact (s.stable c.ends.1).trans d.symm

end Morgan.Bank.Road
