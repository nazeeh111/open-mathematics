import Direct.RepeatCoinPathMass
import Direct.RepeatPrunePath

/-!
# Recovering the original vertex

When a comparison tree is fresh, the prior skip count equals the number
of original pins deleted from the retained face. Each billed entry is
an actual original vertex, with its original label and address. This
lets bounds indexed by the original vertices apply after the policy
has been chosen.
-/

open UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

variable {I : Type} [DecidableEq I] [Fintype I] {t : DT I} {A F : Face I}
    {p : Plan I} {q : List Bool} {d j : ℕ} {e : Entry I}

theorem entries_origin (fresh : Fresh t A) (pins : Under F A)
    (he : e ∈ entries d t p q F j) :
    ∃ r G, e.address = q ++ r ∧ r.length < d ∧ Vertex A t r G e.label ∧
      Under e.face G ∧ e.prior + width e.face = j + width F + r.length ∧
      p e.address e.face e.label = .skip true := by
  induction d generalizing t A F q j with
  | zero => simp [entries] at he
  | succ d ih =>
    cases t with
    | leaf => simp [entries] at he
    | ask i l h =>
      rw [Fresh] at fresh
      obtain ⟨free,fl,fh⟩ := fresh
      have bit := pins.free free
      rw [entries] at he
      cases step : p q F i with
      | keep =>
        simp only [step,bit,List.mem_append] at he
        rcases he with left | right
        · obtain ⟨r,G,addr,len,v,u,num,bill⟩ :=
            ih fl (pins.both i false) left
          rw [width_pin bit] at num
          refine ⟨false :: r,G,by simpa using addr,Nat.succ_lt_succ len,
            .left v,u,?_,bill⟩
          rw [List.length_cons]
          omega
        obtain ⟨r,G,addr,len,v,u,num,bill⟩ :=
          ih fh (pins.both i true) right
        rw [width_pin bit] at num
        refine ⟨true :: r,G,by simpa using addr,Nat.succ_lt_succ len,
          .right v,u,?_,bill⟩
        rw [List.length_cons]
        omega
      | skip bill =>
        simp only [step,List.mem_append] at he
        rcases he with here | left | right
        · cases bill with
          | false => simp at here
          | true =>
            simp only [if_true,List.mem_singleton] at here
            subst e
            exact ⟨[],A,(List.append_nil _).symm,Nat.succ_pos _,.root,pins,rfl,step⟩
        · obtain ⟨r,G,addr,len,v,u,num,billed⟩ :=
            ih fl (pins.drop free false) left
          refine ⟨false :: r,G,by simpa using addr,Nat.succ_lt_succ len,
            .left v,u,?_,billed⟩
          rw [List.length_cons]
          omega
        obtain ⟨r,G,addr,len,v,u,num,billed⟩ :=
          ih fh (pins.drop free true) right
        refine ⟨true :: r,G,by simpa using addr,Nat.succ_lt_succ len,
          .right v,u,?_,billed⟩
        rw [List.length_cons]
        omega

theorem billed_origin (fresh : Fresh t blank) (he : e ∈ billed d t p) :
    ∃ A, Vertex blank t e.address A e.label ∧ e.address.length < d ∧
      Under e.face A ∧ A e.label = none ∧ e.prior + width e.face = width A ∧
      p e.address e.face e.label = .skip true := by
  obtain ⟨r,G,addr,len,v,u,num,bill⟩ := entries_origin fresh (Under.refl blank) he
  simp only [List.nil_append] at addr
  subst r
  refine ⟨G,v,len,u,(v.extends_face fresh).2,?_,bill⟩
  rw [v.width_eq fresh,width_blank,zero_add]
  simpa only [width_blank,Nat.zero_add] using num

end Direct.Repetition.CoinPath
