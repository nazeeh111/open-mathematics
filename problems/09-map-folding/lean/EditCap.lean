import WordEdits

/-! Closure of the two readings and the two exteriors under a local edit. -/
namespace Morgan.DiskWords
open Sweep

variable {x y z w : Word} {s : Int}

theorem Cap.edit (c : Cap x s) (e : Edit true x w) : Cap w s := by
  induction c generalizing w with
  | leaf =>
    cases e with
    | insert h => exact h.left .leaf
    | bud h => rw [List.append_nil]; exact h
    | next h =>
      cases h with
      | insert h => rw [List.append_nil]; exact GapFill.right h .leaf
  | @skip x s b h m ih =>
    rcases e.tail (by omega) with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · simp [h.endSign,step,m] at k
      exact k.right (.skip h m)
    exact .skip (ih k) m
  | @pass x b h m ih =>
    rcases e.head (by omega) with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · exact k.left (.pass h m)
    simp only [step,if_pos m] at k
    rcases k.tail (by omega) with ⟨a,l,rfl⟩|⟨a,l,rfl⟩
    · simp [h.endSign,step,m] at l
      exact l.right (.pass h m)
    exact .pass (ih l) m
  | @split x y s h k ih jh =>
    rcases e.cut with ⟨u,a,rfl⟩|⟨v,a,rfl⟩
    · exact .split (ih a) k
    rw [h.endSign] at a
    rcases a.head (by decide) with ⟨u,b,rfl⟩|⟨u,b,rfl⟩
    · rw [← List.append_assoc]; exact .split (b.right h) k
    exact .split h (jh b)
  | @raise x y s h k ih jh =>
    rcases e.head (by decide) with ⟨u,a,rfl⟩|⟨u,a,rfl⟩
    · exact a.left (.raise h k)
    change Edit false _ _ at a
    rcases a.cut with ⟨v,b,rfl⟩|⟨v,b,rfl⟩
    · have t := b.rev (run_back h.endSign)
      rw [List.reverse_reverse] at t
      simpa using Cap.raise (ih t) k
    rw [run_back h.endSign] at b
    exact .raise h (jh b)
  | @lower x y s h k ih jh =>
    rcases e.tail (by decide) with ⟨u,a,rfl⟩|⟨u,a,rfl⟩
    · simp [h.endSign,run_back k.endSign,step] at a
      exact a.right (.lower h k)
    rcases a.cut with ⟨v,b,rfl⟩|⟨v,b,rfl⟩
    · exact .lower (ih b) k
    rw [h.endSign] at b
    have t := b.rev (run_back k.endSign)
    rw [List.reverse_reverse] at t
    simpa using Cap.lower h (jh t)

theorem Loose.edit (c : Loose x s) (e : Edit false x w) : Loose w s :=
  (c.base.edit (.next e)).frontC rfl

theorem Upper.edit (c : Upper x) (e : Edit true x w) : Upper w := by
  induction c generalizing w with
  | nil =>
    cases e with
    | insert h => rw [List.append_nil]; exact h.upper
  | mark h m ih =>
    rcases e.tail (by omega) with ⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · simp [h.endSign,step,m] at k
      exact (Upper.mark h m).join k.upper
    exact .mark (ih k) m
  | after h k ih =>
    rcases e.tail (by decide) with ⟨u,a,rfl⟩|⟨u,a,rfl⟩
    · simp [h.endSign,k.endSign,step] at a
      exact (Upper.after h k).join a.upper
    rcases a.cut with ⟨v,b,rfl⟩|⟨v,b,rfl⟩
    · exact .after (ih b) k
    rw [h.endSign] at b
    exact .after h (k.edit b)
  | before h k ih =>
    rcases e.cut with ⟨u,a,rfl⟩|⟨u,a,rfl⟩
    · exact .before (ih a) k
    rw [h.endSign] at a
    rcases a.head (by decide) with ⟨v,b,rfl⟩|⟨v,b,rfl⟩
    · rw [← List.append_assoc]; exact .before (h.join b.upper) k
    change Edit false _ _ at b
    have t := b.rev (run_back k.endSign)
    rw [List.reverse_reverse] at t
    simpa using Upper.before h (k.edit t)

end Morgan.DiskWords
