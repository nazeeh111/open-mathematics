import FormulaTape
import ProgramEncoding

/-! The four kinds of tests as bounded searches over variable and
clause indices. This proves uniformity even for sparse natural names. -/
namespace ThreeRows.Bounded
open Source Encoding Stamps Transmission

def hitsLeft (t l k v : Nat) :=
  (∃ i, i < t ∧ (i = k ∧ v = 10*i)) ∨
  (∃ j, j < l ∧ (t+j = k ∧ (10*t+1+14*j < v ∧ v < 10*t+1+14*j+14))) ∨
  (t+l = k ∧ ∃ j, j < l ∧ v = 10*t+1+14*j+11) ∨
  (∃ i, i < t ∧ ((t+l+1+2*i+1 = k ∧ v = 10*i+1) ∨
                 (t+l+1+2*i+0 = k ∧ v = 10*i+5)))

theorem left_iff (t l k v : Nat) :
    hitsLeft t l k v ↔ (∃ a : Tag t l, number a = k ∧ Left a v) := by
  constructor
  · rintro (⟨i,hi,e,h⟩|⟨j,hj,e,h,g⟩|⟨e,j,hj,h⟩|⟨i,hi,⟨e,h⟩|⟨e,h⟩⟩)
    · exact ⟨.var ⟨i,hi⟩,e,h⟩
    · refine ⟨.clause ⟨j,hj⟩,e,v-(10*t+1+14*j),by omega,by omega,?_⟩
      unfold C z; dsimp only; omega
    · exact ⟨.divider,e,⟨j,hj⟩,h⟩
    · exact ⟨.occurrence ⟨i,hi⟩ true,e,h⟩
    · exact ⟨.occurrence ⟨i,hi⟩ false,e,h⟩
  · rintro ⟨a,e,h⟩
    cases a with
    | var i => exact .inl ⟨i.val,i.isLt,e,h⟩
    | clause j =>
      obtain ⟨w,hw,gw,u⟩ := h
      unfold C z at u
      exact .inr (.inl ⟨j.val,j.isLt,e,by omega,by omega⟩)
    | divider =>
      obtain ⟨j,u⟩ := h
      exact .inr (.inr (.inl ⟨e,j.val,j.isLt,u⟩))
    | occurrence i b =>
      refine .inr (.inr (.inr ⟨i.val,i.isLt,?_⟩))
      cases b
      · exact .inr ⟨e,h⟩
      · exact .inl ⟨e,h⟩

def hitsRight (s : Input) (k v : Nat) :=
  let l := s.length
  let t := 3*l
  (∃ i, i < t ∧ (i = k ∧ (10*i < v ∧ v < 10*i+10))) ∨
  (∃ j, j < l ∧ (t+j = k ∧ v = 10*t+1+14*j)) ∨
  (t+l = k ∧ ∃ i, i < t ∧ v = 10*i+7) ∨
  (∃ j, j < l ∧ ∃ a, a < 3 ∧
    (t+l+1+2*slot s j a+(raw s j a).2.toNat = k ∧ v = 10*t+1+14*j+(4*a+1)))

theorem right_iff (s : Input) (k v : Nat) :
    hitsRight s k v ↔ ∃ a, number a = k ∧ Right (rename s) a v := by
  constructor
  · rintro (⟨i,hi,e,h,g⟩|⟨j,hj,e,h⟩|⟨e,i,hi,h⟩|⟨j,hj,a,ha,e,h⟩)
    · refine ⟨.var ⟨i,hi⟩,e,v-10*i,by omega,by omega,?_⟩
      unfold V; dsimp only; omega
    · exact ⟨.clause ⟨j,hj⟩,e,h⟩
    · exact ⟨.divider,e,⟨i,hi⟩,h⟩
    · let j' : Fin s.length := ⟨j,hj⟩
      let a' : Fin 3 := ⟨a,ha⟩
      refine ⟨.occurrence ((rename s).name j' a') ((rename s).positive j' a'),?_,
        j',a',rfl,rfl,h⟩
      unfold slot at e
      have u : raw s j a = literal s j' a' := raw_at s j' a'
      rw [u] at e
      exact e
  · rintro ⟨a,e,h⟩
    cases a with
    | var i =>
      obtain ⟨u,hu,gu,vv⟩ := h
      unfold V at vv
      exact .inl ⟨i.val,i.isLt,e,by omega,by omega⟩
    | clause j => exact .inr (.inl ⟨j.val,j.isLt,e,h⟩)
    | divider =>
      obtain ⟨i,u⟩ := h
      exact .inr (.inr (.inl ⟨e,i.val,i.isLt,u⟩))
    | occurrence i b =>
      obtain ⟨j,a,rfl,rfl,hj⟩ := h
      refine .inr (.inr (.inr ⟨j.val,j.isLt,a.val,a.isLt,?_,hj⟩))
      unfold slot
      rw [raw_at]
      exact e

variable {X : Type} (d : Data X) {k v : X → Nat}

theorem Data.leftHits (hk : Calc d.state k) (hv : Calc d.state v) :
    Test d.state (fun x => hitsLeft (d.t x) (d.l x) (k x) (v x)) := by
  have i := Calc.index d.state
  have l := (Calc.k _ 10).mul i
  have c := (((Calc.k _ 10).mul d.vars.up).add (Calc.k _ 1)).add ((Calc.k _ 14).mul i)
  have b := d.vars.add d.ell
  have u := (b.up.add (Calc.k _ 1)).add ((Calc.k _ 2).mul i)
  unfold hitsLeft
  refine Test.or (d.vars.any ?_) (Test.or (d.ell.any ?_) (Test.or ?_ (d.vars.any ?_)))
  · exact (i.eq hk.up).and (hv.up.eq l)
  · exact ((d.vars.up.add i).eq hk.up).and ((c.lt hv.up).and (hv.up.lt (c.add (Calc.k _ 14))))
  · refine (b.eq hk).and (d.ell.any ?_)
    exact hv.up.eq (c.add (Calc.k _ 11))
  · exact (((u.add (Calc.k _ 1)).eq hk.up).and (hv.up.eq (l.add (Calc.k _ 1)))).or
      (((u.add (Calc.k _ 0)).eq hk.up).and (hv.up.eq (l.add (Calc.k _ 5))))

theorem Data.rightHits (hk : Calc d.state k) (hv : Calc d.state v) :
    Test d.state (fun x => hitsRight (d.src x) (k x) (v x)) := by
  have j := Calc.index d.state
  have l := (Calc.k _ 10).mul j
  have c := (((Calc.k _ 10).mul d.vars.up).add (Calc.k _ 1)).add ((Calc.k _ 14).mul j)
  have b := d.vars.add d.ell
  dsimp only [hitsRight]
  refine Test.or (d.vars.any ?_) (Test.or (d.ell.any ?_) (Test.or ?_ (d.ell.any ?_)))
  · exact (j.eq hk.up).and ((l.lt hv.up).and (hv.up.lt (l.add (Calc.k _ 10))))
  · exact ((d.vars.up.add j).eq hk.up).and (hv.up.eq c)
  · refine (b.eq hk).and (d.vars.any ?_)
    exact hv.up.eq (l.add (Calc.k _ 7))
  · refine (Calc.k _ 3).any ?_
    have i := Calc.index d.more.state
    have a := d.more.more.position j.up i
    have s := d.more.more.sign j.up i
    have tag := ((b.up.up.add (Calc.k _ 1)).add ((Calc.k _ 2).mul a)).add s
    exact (tag.eq hk.up.up).and
      (hv.up.up.eq (c.up.add (((Calc.k _ 4).mul i).add (Calc.k _ 1))))

abbrev Data.p (d : Data X) (x : X) := program (rename (d.src x))

/-- A finite-valued function can be used to select any one of a fixed
finite family of expressions. -/
def Choice {A : Type} (ρ : X → State) (w : X → A) :=
  ∀ F : A → X → Nat, (∀ a, Calc ρ (F a)) → Calc ρ (fun x => F (w x) x)

theorem Data.letter (hk : Calc d.state k) (hv : Calc d.state v) :
    Choice d.state (fun x => (d.p x).tile (k x) (v x)) := by
  have a := (d.leftHits hk hv).congr (fun x => left_iff _ _ _ _)
  have b := (d.rightHits hk hv).congr (fun x => right_iff _ _ _)
  intro F h
  classical
  apply (a.ite (h .x) (b.ite (h .y) (h .z))).congr
  intro x
  simp only [p,program,tile]
  split <;> first | rfl | split <;> rfl

end ThreeRows.Bounded
