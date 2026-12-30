import Links

/-! Decode the list of paired unit edges in its actual perimeter order.
    A label interval [a,z] is between two visits to the same target vertex.
    The angle of this partial list is the sum of its sectors in that interval. -/
namespace Nets.Rim
open Plan

def partner : Plan → Nat → Nat → Nat
  | stop, _, _ => 0
  | visit _ b t, a, i =>
    let x := a+1+b.width
    if i=a then x else if i<x then partner b (a+1) i else
    if i=x then a else partner t (x+1) i

structure Reading (w : Word) (s : Int) (g : Glue) (a z : Nat) (p : Plan) : Prop where
  len : a+p.width=z
  raw : Raw w (s+a) p
  angles : angle w (s+a) p =
    prefixSum w s g (g.last a) (z+1)-prefixSum w s g (g.last a) a
  pairs : ∀ i, a≤i → i<z → partner p a i=g.mate i

variable {w F : Word} {s : Int} {P a z : Nat} {g : Glue} {p : Plan}

theorem step (w : Word) (s : Int) (g : Glue) (a : Nat) :
    prefixSum w s g (g.last a) (a+1)=prefixSum w s g (g.last a) a+mass w s a := by
  unfold prefixSum
  rw [tally, if_pos rfl]

theorem Valid.jump (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    {i : Nat} (il : i<P) (lt : i<g.mate i) :
    prefixSum w s g (g.last i) (g.mate i+1)=prefixSum w s g (g.last i) i+mass w s i := by
  rw [← step]
  apply tally.restrict (i+1) (g.mate i+1) (by omega)
  intro j a b
  have p := v.toSlot i il
  have ne : g.last j≠g.last i := by
    intro eq
    have h := v.adjacent hf turn i j il (by omega) eq.symm (by omega)
    omega
  simp [ne]

theorem Valid.openPair (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    (la : a<P) (h : a < g.mate a) : g.last (a+1)=g.mate a := by
  have l := v.toSlot a la
  rw [v.across a (by omega), v.ends hf turn _ l (by rw [v.invol a la];omega)]

theorem Reading.full (d : Reading w s g (a+1) (g.mate a) p)
    (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    (la : a<P) (o : a<g.mate a) :
    Full w (s+↑(a+1:Nat)) p := by
  have l := v.toSlot a la
  have hi : prefixSum w s g (g.mate a) P =
      prefixSum w s g (g.mate a) (g.mate a+1) := by
    apply tally.restrict (g.mate a+1) P (by omega)
    intro i big small
    have h := v.latest _ small
    simp [show g.last i ≠ g.mate a by omega]
  have lo : prefixSum w s g (g.mate a) (a+1)=0 := by
    apply Eq.trans _ (tally.zero (a+1))
    apply tally.ext
    intro i small
    have ne : g.last i ≠ g.mate a := by
      intro eq
      have := v.first hf turn la o (by omega) eq
      omega
    simp [ne]
  have e := v.full _ l (v.ends hf turn _ l (by rw [v.invol a la];omega))
  unfold Full
  rw [d.angles,v.openPair hf turn la o,lo,← hi,Int.sub_zero]
  exact e

theorem Valid.decode {a z : Nat} (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    (az : a≤z) (lz : z<P) (eq : g.last a=g.last z) :
    ∃ p, Reading w s g a z p := by
  have la : a<P := by omega
  have sec := v.sector a la
  by_cases empty : a=z
  · subst z
    exact ⟨stop,by constructor
                   · simp [width]
                   · rw [Raw]; exact sec
                   · rw [stopAngle,step,mass]; omega
                   · intro i h k; omega⟩
  have lo : a<g.mate a := by
    have d := v.diff a la
    have s := v.latest z lz
    have b := v.ends hf turn a la
    omega
  have hi := v.adjacent hf turn a z la lz eq (by omega)
  have tm := v.toSlot a la
  have e := v.openPair hf turn la lo
  have el := v.ends hf turn (g.mate a) tm (by rw [v.invol a la];omega)
  obtain ⟨b,hb⟩ := v.decode hf turn (a:=a+1) (z:=g.mate a) lo tm (e.trans el.symm)
  have he := v.across (g.mate a) (by omega)
  rw [v.invol a la] at he
  obtain ⟨t,ht⟩ := v.decode hf turn hi lz (he.trans eq)
  have x := hb.len
  have y := ht.len
  have u : s+a+1=s+↑(a+1:Nat) := by omega
  have k : s+a+1+b.width+1=s+↑(g.mate a+1:Nat) := by omega
  refine ⟨visit 1 b t,?_,?_,?_,?_⟩
  · rw [width]; omega
  · rw [Raw,k,u]
    exact ⟨rfl,sec.1,sec.2,hb.full v hf turn la lo,hb.raw,ht.raw⟩
  · have h := ht.angles
    rw [he, v.jump hf turn la lo,mass] at h
    rw [visitAngle,show s+a+↑(1:Nat)+b.width+↑(1:Nat)=s+↑(g.mate a+1:Nat) by omega]
    omega
  · intro i l r
    rw [partner]
    rw [x]
    split
    · rename_i e; rw [e]
    split
    · exact hb.pairs i (by omega) (by omega)
    split
    · rename_i e; rw [e,v.invol a la]
    exact ht.pairs i (by omega) r
termination_by z-a
decreasing_by all_goals omega

theorem Valid.rootAngle (v : Valid w s P g) : w s=(-1) := by
  have h := v.full 0 v.pos v.root
  have r : prefixSum w s g 0 P = prefixSum w s g 0 1 := by
    apply tally.restrict 1 P v.pos
    intro i pos li
    have := v.latest i li
    simp [show g.last i≠0 by omega]
  have p := v.sector 0 v.pos
  rw [r] at h
  simp [prefixSum,tally,mass,v.root] at h
  simp at p
  omega

theorem Valid.read (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    (periodic : w (s+P)=w s) :
    ∃ p, p.width=P ∧ RawLeaf w s p ∧ ∀ i, i<P → partner p 0 i=g.mate i := by
  have l := v.toSlot 0 v.pos
  have z := v.seam
  have ne := v.diff 0 v.pos
  have lo : 0<g.mate 0 := by omega
  have eh := v.openPair hf turn v.pos lo
  have el := v.ends hf turn _ l (by rw [v.invol 0 v.pos];omega)
  obtain ⟨b,hb⟩ := v.decode hf turn lo l (eh.trans el.symm)
  have len := hb.len
  have a := v.rootAngle
  have endEq : s+1+b.width+1=s+P := by omega
  have ra := hb.raw
  have full := hb.full v hf turn v.pos lo
  simp only [Nat.zero_add,Int.ofNat_one] at ra full
  refine ⟨visit 1 b stop,by simp only [width];omega,?_,?_⟩
  · rw [RawLeaf, Raw, Raw, endEq,periodic]
    exact ⟨a,a,rfl,by omega,by omega,full,ra,by omega,by omega⟩
  · intro i li
    rw [partner]
    rw [show 0+1+b.width=g.mate 0 by omega]
    split
    · rename_i h; rw [h]
    split
    · exact hb.pairs i (by omega) (by omega)
    split
    · rename_i h; rw [h,v.invol _ v.pos]
    omega

end Nets.Rim
