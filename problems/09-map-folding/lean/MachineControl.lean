import MachineBounds

/-! Branches and a compositional time bound for a counted sequence
of loop iterations. The loop count is a proof parameter. The machine
observes only whether the designated register is nonzero. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block

variable {X : Type} {B u : X → Nat} {f g h : X → Bank} {k : Nat}

theorem Works.branch (base : Nat) (skip test : (n : Nat) → Cell n → Bool)
    (pos : PBound B u) {cond : X → Bool}
    (run : ∀ n, base ≤ n → ∀ x i, i < u x → skip n ((f x).atCell n i) = true)
    (stop : ∀ n, base ≤ n → ∀ x, skip n ((f x).atCell n (u x)) = false)
    (ok : ∀ n, base ≤ n → ∀ x, test n ((f x).atCell n (u x)) = cond x)
    (yes : Works B f g) (no : Works B f h) :
    Works B f (fun x => if cond x then g x else h x) := by
  obtain ⟨c,hc⟩ := pos
  obtain ⟨i,hi⟩ := yes
  obtain ⟨j,hj⟩ := no
  refine ⟨base+i+j,fun n hn => ?_⟩
  have en : base ≤ n := by omega
  obtain ⟨p,v,hp⟩ := hi n (by omega)
  obtain ⟨q,w,hq⟩ := hj n (by omega)
  let ret : Block (Cell n) := back Cell.origin
  let ctrl := (seek (skip n)).seq (ifThen (test n) (ret.seq p) (ret.seq q))
  let cost := (((Poly.const 4).mul c).add (.const 3)).add (v.add w)
  refine ⟨ctrl,cost,fun x => ?_⟩
  have y := hc x
  have seeked (b t) := seek_right (b := b) (t := t) (run n en x) (stop n en x)
  have home (b t) := back_home (b := b) (t := t) (d := u x) ((f x).origin n)
  have z : test n (Head.mk (u x) ((f x).atCell n)).see = cond x := ok n en x
  cases e : cond x with
  | true =>
    obtain ⟨d,hd,good⟩ := hp x
    refine ⟨2*u x+1+(1+(2*u x+1+d)),by dsimp [cost,Poly.atN]; omega,?_⟩
    simp [e]
    exact fun b t => (seeked b t).seq (Executes.yes (z.trans e) ((home b _).seq (good b _)))
  | false =>
    obtain ⟨d,hd,good⟩ := hq x
    refine ⟨2*u x+1+(1+(2*u x+1+d)),by dsimp [cost,Poly.atN]; omega,?_⟩
    simp [e]
    exact fun b t => (seeked b t).seq (Executes.no (z.trans e) ((home b _).seq (good b _)))

theorem Works.zero (k : Nat) (yes : Works B f g) (no : Works B f h) :
    Works B f (fun x => if (f x).reg k = 0 then g x else h x) := by
  have r := Works.branch (k+1) (fun _ _ => false) (fun _ c => !present k c)
    (PBound.kon B 0) (cond := fun x => decide ((f x).reg k = 0))
    (fun _ _ _ _ e => by omega) (fun _ _ _ => rfl)
    (fun n hn x => by simp only [present_eq (show k < n from hn)]; cases (f x).reg k <;> simp) yes no
  simpa using r

theorem Works.digit (choice : Bool) (p : PBound B (fun x => (f x).reg k))
    (yes : Works B f g) (no : Works B f h) :
    Works B f (fun x =>
      let w := if choice then (f x).cert else (f x).input
      if w[(f x).reg k]?.getD false then g x else h x) := by
  refine Works.branch (k+1) (fun _ => present k)
    (fun _ c => if choice then c.guess else c.source.getD false)
    p ?_ ?_ ?_ yes no
  · intro n hn x i hi
    simp [present_eq (show k < n from hn),hi]
  · intro n hn x
    simp [present_eq (show k < n from hn)]
  · intro n hn x
    cases choice <;> rfl

abbrev LoopIndex (u : X → Nat) := {a : X × Nat // a.2 < u a.1}

theorem Works.repeat (pos : PBound B u) (k : Nat) (s : X → Nat → Bank)
    (go : ∀ x i, i < u x → 0 < (s x i).reg k)
    (done : ∀ x, (s x (u x)).reg k = 0)
    (body : Works (fun a : LoopIndex u => B a.val.1)
      (fun a => s a.val.1 a.val.2) (fun a => s a.val.1 (a.val.2+1))) :
    Works B (fun x => s x 0) (fun x => s x (u x)) := by
  obtain ⟨v,hv⟩ := pos
  obtain ⟨j,hj⟩ := body
  refine ⟨k+1+j,fun n hn => ?_⟩
  have hk : k < n := by omega
  obtain ⟨p,w,step⟩ := hj n (by omega)
  let ctrl := loop (present k) p
  refine ⟨ctrl,(Poly.const 1).add (v.mul ((Poly.const 1).add w)),fun x => ?_⟩
  have run (i l : Nat) (eq : i+l = u x) :
      ∃ d, d ≤ 1+l*(1+w.atN (B x)) ∧ ∀ b t,
        Executes ctrl b t ((s x i).start n) d ((s x (u x)).start n) := by
    induction l generalizing i with
    | zero =>
      have hi : i = u x := by omega
      subst i
      refine ⟨1,by omega,fun _ _ => loop_done ?_⟩
      change present k ((s x (u x)).atCell n 0) = false
      simp [present_eq hk,done]
    | succ l ih =>
      have hi : i < u x := by omega
      obtain ⟨d,hd,r⟩ := step ⟨(x,i),hi⟩
      obtain ⟨a,ha,h⟩ := ih (i+1) (by omega)
      refine ⟨1+d+a,?_,fun b t => loop_more ?_ (r b _) (h b _)⟩
      · change d ≤ w.atN (B x) at hd
        rw [Nat.succ_mul]
        omega
      · change present k ((s x i).atCell n 0) = true
        simp [present_eq hk,go x i hi]
  obtain ⟨d,hd,r⟩ := run 0 (u x) (Nat.zero_add _)
  exact ⟨d,Nat.le_trans hd (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hv x)) 1),r⟩

end ThreeRows.Bounded.Tableau.TapeMachine
