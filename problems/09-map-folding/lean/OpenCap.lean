import DiskWords

/-! Cut a cap open at either end. These statements retain the signed balance. -/
namespace Morgan.DiskWords
open Sweep

variable {w x y z : Word} {s t : Int} {a b : Nat}

theorem Cap.not_empty (p : Cap x s) : x ≠ [] := by
  intro e
  have h := p.bounds.1
  rw [e] at h
  contradiction

theorem peel_first (h : x++y = a::w) (l : x ≠ []) :
    ∃ u, x = a::u ∧ w = u++y := by
  cases x with
  | nil => contradiction
  | cons b x => simp at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨_,rfl,rfl⟩

theorem peel_last (h : x++y = w++[a]) (l : y ≠ []) :
    ∃ u, y = u++[a] ∧ w = x++u := by
  have eq : y.reverse++x.reverse = a::w.reverse := by
    simpa using congrArg List.reverse h
  obtain ⟨u,g,f⟩ := peel_first eq (by simpa)
  exact ⟨u.reverse,by simpa using congrArg List.reverse g,by simpa using congrArg List.reverse f⟩

theorem last_eq (h : x++[a] = y++[b]) : x = y ∧ a = b := by
  simpa [and_comm] using congrArg List.reverse h

theorem Upper.rev (h : Upper x) : Upper x.reverse := by
  induction h with
  | nil => exact .nil
  | mark _ m ih =>
    simpa using (Upper.mark .nil m).join ih
  | after _ h ih => simpa using (Upper.before .nil h).join ih
  | before _ h ih => simpa using (Upper.after .nil h).join ih

theorem Loose.rev (h : Loose x s) : Loose x.reverse s := by
  induction h with
  | nil => exact .nil
  | mark _ m ih =>
    simpa [Int.add_comm] using (Loose.mark .nil m).join ih
  | after _ h ih => simpa using (Loose.before .nil h).join ih
  | before _ h ih => simpa using (Loose.after .nil h).join ih

theorem Loose.base (h : Loose x s) : Cap (2::x) s := by
  simpa using Loose.fill .leaf h

theorem Cap.frontC (h : Cap x s) (e : x = 2::w) : Loose w s := by
  induction h generalizing w with
  | leaf => simp at e; subst w; exact .nil
  | @skip x _ b h m ih =>
    obtain ⟨u,l,rfl⟩ := peel_first e h.not_empty
    exact .mark (ih l) m
  | pass _ m _ => simp at e; omega
  | split h k ih _ =>
    obtain ⟨u,l,rfl⟩ := peel_first e h.not_empty
    exact .before (ih l) k
  | raise => simp at e
  | lower h k ih _ =>
    rw [List.append_assoc] at e
    obtain ⟨u,l,rfl⟩ := peel_first e h.not_empty
    rw [← List.append_assoc]
    exact .after (ih l) k

theorem Cap.frontR (h : Cap x s) (e : x = 3::w) :
    ∃ p q t, Cap p t ∧ Cap q (s-t) ∧ w = p.reverse++q := by
  induction h generalizing w with
  | leaf => simp at e
  | @skip x s b h m ih =>
    obtain ⟨u,l,rfl⟩ := peel_first e h.not_empty
    obtain ⟨p,q,t,hp,hq,rfl⟩ := ih l
    exact ⟨p,q++[b],t,hp,by rw [show s + sign b - t = s - t + sign b by omega]; exact .skip hq m,List.append_assoc ..⟩
  | pass _ m _ => simp at e; omega
  | split h k ih _ =>
    obtain ⟨u,l,rfl⟩ := peel_first e h.not_empty
    obtain ⟨p,q,t,hp,hq,rfl⟩ := ih l
    exact ⟨p,_,t,hp,.split hq k,List.append_assoc ..⟩
  | @raise x y t a b _ _ =>
    simp at e
    exact ⟨x,y,t,a,by simpa using b,e.symm⟩
  | lower h k ih _ =>
    rw [List.append_assoc] at e
    obtain ⟨u,l,rfl⟩ := peel_first e h.not_empty
    obtain ⟨p,q,t,hp,hq,rfl⟩ := ih l
    exact ⟨p,_,t,hp,.lower hq k,by simp⟩

theorem Cap.backR (h : Cap x s) (e : x = w++[3]) :
    ∃ p q, Cap p s ∧ Cap q 0 ∧ w = p++q.reverse := by
  induction h generalizing w with
  | leaf => have := (last_eq (x:=[]) e).2; contradiction
  | skip _ m _ => have := (last_eq e).2; omega
  | @pass x b _ m _ =>
    change (b::x)++[b] = _ at e
    have := (last_eq e).2; omega
  | @split x y s h k _ ih =>
    rw [show x++3::y = (x++[3])++y by simp] at e
    obtain ⟨u,l,rfl⟩ := peel_last e k.not_empty
    obtain ⟨p,q,hp,hq,rfl⟩ := ih l
    exact ⟨_,q,.split h hp,hq,by simp⟩
  | @raise x y t h k _ ih =>
    change (3::x.reverse)++y = _ at e
    obtain ⟨u,l,rfl⟩ := peel_last e k.not_empty
    obtain ⟨p,q,hp,hq,rfl⟩ := ih l
    exact ⟨_,q,.raise h hp,hq,by simp⟩
  | lower h k _ _ => exact ⟨_,_,h,k,(last_eq e).1.symm⟩

theorem Cap.backC (h : Cap x s) (e : x = w++[2]) :
    Upper w ∧ (∀ y, Cap y 0 → Cap (w++y) s) ∧
      ∀ y, Cap y (-s) → Cap (w.reverse++y) 0 := by
  induction h generalizing w with
  | leaf =>
    have := (last_eq (x:=[]) e).1
    subst w; simp; exact .nil
  | skip _ m _ => have := (last_eq e).2; omega
  | @pass x b _ m _ =>
    change (b::x)++[b] = _ at e
    have := (last_eq e).2; omega
  | @split x y s h k _ ih =>
    rw [show x++3::y = (x++[3])++y by simp] at e
    obtain ⟨u,l,rfl⟩ := peel_last e k.not_empty
    obtain ⟨v,a,b⟩ := ih l
    refine ⟨by simpa using (Upper.after .nil h).join v,?_,?_⟩
    · intro z hz
      simpa using Cap.split h (a _ hz)
    intro z hz
    simpa using b (3::(x.reverse++z)) (by simpa using (Cap.raise h hz))
  | @raise x y s h k _ ih =>
    change (3::x.reverse)++y = _ at e
    obtain ⟨u,l,rfl⟩ := peel_last e k.not_empty
    obtain ⟨v,a,b⟩ := ih l
    refine ⟨by simpa using (Upper.before .nil h).join v,?_,?_⟩
    · intro z hz
      simpa using Cap.raise h (a _ hz)
    intro z hz
    simp only [Int.neg_zero] at hz
    simpa using b (x++3::z) (by simpa using (Cap.split h hz))
  | lower => have := (last_eq e).2; contradiction

end Morgan.DiskWords
