import PulseTrace

/-! A noncrossing system of paired pulses. All pulses inside a pair are
paired. The first argument records those left exposed, in contour order. -/
namespace Morgan.DiskWords
open Sweep

def Together (a b : Pulse) :=
  a.mark < 2 ∧ b.mark < 2 ∧
  ((b.h = a.h+1 ∧ a.mark = b.mark) ∨
    (pos a.h = false ∧ a.mark ≠ b.mark ∧ (b.h = a.h ∨ b.h = a.h+2)))

inductive Weave : List Pulse → List Pulse → Prop where
  | nil : Weave [] []
  | bare {a : Pulse} (small : a.mark < 2) : Weave [a] [a]
  | app {a b c d} : Weave a b → Weave c d → Weave (a++c) (b++d)
  | clasp {a b m} : Together a b → Weave [] m → Weave [] (a::(m++[b]))

variable {a b : Pulse} {i j h k : Int} {w x y : Word} {u v m : List Pulse}

theorem Track.singleton (m : a.mark < 2) : Track a.h [a.mark] a.h [a] :=
  .step (u:=[]) .nil m (.turns .nil)

theorem Track.pad (t : Track h x k u) (s : Bent i w h) (e : Bent k y j) :
    Track i ((w++x)++y) j u := by simpa using (Track.pre s t).app (.turns e)

def Grow (u v : List Pulse) (h k : Int) :=
  ∃ x y, Track h x k u ∧ Track h y k v ∧ Change (pos h) x y

theorem Grow.pad (g : Grow u v h k) (i j : Int) : Grow u v i j := by
  obtain ⟨w,t⟩ := Bent.between i h
  obtain ⟨z,l⟩ := Bent.between k j
  obtain ⟨x,y,r,q,c⟩ := g
  exact ⟨_,_,r.pad t l,q.pad t l,(Change.left w (by rw [t.run_eq]; exact c)).right _⟩

theorem Together.make (t : Together a b) :
    ∃ x, Bent a.h x b.h ∧ Change (pos a.h) x (a.mark::(x++[b.mark])) := by
  obtain ⟨ma,mb,g⟩ := t
  rcases g with ⟨j,h⟩|⟨f,d,e|e⟩
  · rw [j,← h]
    exact ⟨[2],.up .nil,.matchOne _ ma⟩
  · rw [f,e]
    exact ⟨[],.nil,.matchZero ma mb d⟩
  rw [f,e,show a.h+2=a.h+1+1 by omega]
  exact ⟨[2,2],.up (.up .nil),.matchTwo ma mb d⟩

theorem Grow.clasp (t : Together a b) (g : Grow [] m a.h b.h) :
    Grow [] (a::(m++[b])) a.h b.h := by
  obtain ⟨x,r,f⟩ := t.make
  obtain ⟨l,y,u,d,c⟩ := g
  have e : Track a.h x b.h [] := .turns r
  have v : Change (pos a.h) x y := (e.same u _).1.trans c
  refine ⟨x,a.mark::(y++[b.mark]),e,.step (u:=[]) .nil t.1 (d.app (.singleton t.2.1)),
    f.trans ?_⟩
  exact Change.left [a.mark] (by
    rw [run_cons,run_nil,step,if_pos t.1]
    exact v.right _)

theorem Weave.grow (t : Weave u v) (i j : Int) : Grow u v i j := by
  induction t generalizing i j with
  | nil =>
    obtain ⟨x,r⟩ := Bent.between i j
    exact ⟨x,x,.turns r,.turns r,.same⟩
  | @bare a h =>
    apply Grow.pad (h:=a.h) (k:=a.h)
    exact ⟨_,_,.singleton h,.singleton h,.same⟩
  | app _ _ ih jh =>
    obtain ⟨x,y,l,r,p⟩ := ih i j
    obtain ⟨z,w,s,t,q⟩ := jh j j
    exact ⟨_,_,l.app s,r.app t,p.both (by rw [r.run_eq]; exact q)⟩
  | clasp l _ ih => exact (Grow.clasp l (ih _ _)).pad _ _

theorem Weave.change (t : Weave u v) (l : Track i x j u) (r : Track i y j v) :
    Change (pos i) x y := by
  obtain ⟨_,_,a,b,e⟩ := t.grow i j
  exact (l.same a _).1.trans (e.trans (b.same r _).1)

end Morgan.DiskWords
