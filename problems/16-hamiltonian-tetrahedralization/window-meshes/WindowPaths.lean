import Std

/-!
A triangle is named by its position in a recursive boundary patch.
False means top or left and true means bottom or right.
A walk lists its actual vertices. Coverage is a permutation, so the
disjointness assertion includes singleton paths and repeated port names.
No geometric predicate or external certificate is an axiom of this file.
-/
namespace WindowPaths

inductive Shape where
  | terminal
  | window (s : Shape)
  | exchange (s : Shape)
  | pinch (s : Shape)
  | seq (s t : Shape)

inductive Node where
  | base (row : Bool)
  | gate (side : Bool)
  | inside (x : Node)
  | west (x : Node)
  | east (x : Node)

open Shape Node

def sites : Shape → List Node
  | .terminal => [.base false, .base true]
  | .window s => [.gate false, .gate true] ++ (sites s).map inside
  | .exchange s | .pinch s => sites s
  | .seq s t => (sites s).map west ++ (sites t).map east

def port : Shape → Bool → Bool → Node
  | .terminal, r, _ => base r
  | .window s, false, b => inside (port s false b)
  | .window _, true, b => gate b
  | .exchange s, r, b => port s (!r) b
  | .pinch s, r, b => port s b r
  | .seq s _, r, false => west (port s r false)
  | .seq _ t, r, true => east (port t r true)

inductive Edge : Shape → Node → Node → Prop where
  | rung : Edge terminal (base false) (base true)
  | insideE {s x y} : Edge s x y → Edge (window s) (inside x) (inside y)
  | gateE (s) (b) : Edge (window s) (gate b) (inside (port s true b))
  | cross (s) : Edge (window s) (gate false) (gate true)
  | mirror {s x y} : Edge s x y → Edge (exchange s) x y
  | transposed {s x y} : Edge s x y → Edge (pinch s) x y
  | westE {s x y} (t) : Edge s x y → Edge (seq s t) (west x) (west y)
  | eastE {t x y} (s) : Edge t x y → Edge (seq s t) (east x) (east y)
  | seam (s t) (r) : Edge (seq s t) (west (port s r true)) (east (port t r false))
  | symm {s x y} : Edge s x y → Edge s y x

inductive Walk (s : Shape) : Node → Node → List Node → Prop where
  | one (v) : Walk s v v [v]
  | join {u v w x a b} :
      Walk s u v a → Edge s v w → Walk s w x b → Walk s u x (a ++ b)

theorem Walk.map {s t : Shape} {u v a} (h : Walk s u v a) (f : Node → Node)
    (e : ∀ {i j}, Edge s i j → Edge t (f i) (f j)) :
    Walk t (f u) (f v) (a.map f) := by
  induction h with
  | one v => exact Walk.one (f v)
  | join _ k _ p q =>
    rw [List.map_append]
    exact p.join (e k) q

theorem Walk.rev {s : Shape} {u v a} (h : Walk s u v a) :
    Walk s v u a.reverse := by
  induction h with
  | one v => exact Walk.one v
  | join _ k _ p q =>
    rw [List.reverse_append]
    exact q.join k.symm p

def Rows (s : Shape) : Prop :=
  ∃ a b, Walk s (port s false false) (port s false true) a ∧
    Walk s (port s true false) (port s true true) b ∧ (a ++ b).Perm (sites s)

def Ends (s : Shape) : Prop :=
  ∃ a b, Walk s (port s false false) (port s true false) a ∧
    Walk s (port s false true) (port s true true) b ∧ (a ++ b).Perm (sites s)

def Across (s : Shape) : Prop :=
  ∀ i j, ∃ a, Walk s (port s false i) (port s true j) a ∧ a.Perm (sites s)

def exceptional : Shape → Bool
  | .terminal => true
  | .window s | .exchange s => exceptional s
  | .pinch _ | .seq _ _ => false

def valid : Shape → Prop
  | .terminal => True
  | .window s | .exchange s => valid s
  | .pinch s => valid s ∧ exceptional s = false
  | .seq s t => valid s ∧ valid t

private theorem reorder (a b c d : List Node) :
    (a ++ b ++ c ++ d).Perm (a ++ c ++ b ++ d) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁:=b) (l₂:=c)).append_left a).append_right d

private theorem joinperm {s t a b c d}
    (ha : (a ++ b : List Node).Perm (sites s))
    (hc : (c ++ d : List Node).Perm (sites t)) :
    (a.map west ++ c.map east ++ b.map west ++ d.map east).Perm (sites (seq s t)) := by
  apply (reorder _ _ _ _).trans
  simpa only [List.map_append, List.append_assoc, sites] using
    (ha.map west).append (hc.map east)

theorem seqRows {s t : Shape} (a : Rows s) (b : Rows t) : Rows (seq s t) := by
  obtain ⟨u,v,hu,hv,hs⟩ := a
  obtain ⟨x,y,hx,hy,ht⟩ := b
  refine ⟨_,_,(hu.map west (Edge.westE t)).join (.seam s t false)
            (hx.map east (Edge.eastE s)),
          (hv.map west (Edge.westE t)).join (.seam s t true)
            (hy.map east (Edge.eastE s)),?_⟩
  simpa only [List.append_assoc] using joinperm hs ht

theorem seqLeft {s t : Shape} (a : Ends s) (b : Rows t) : Ends (seq s t) := by
  obtain ⟨u,v,hu,hv,hs⟩ := a
  obtain ⟨x,y,hx,hy,ht⟩ := b
  refine ⟨_,_,hu.map west (Edge.westE t),
      ((hx.map east (Edge.eastE s)).rev.join (.symm (.seam s t false))
          (hv.map west (Edge.westE t))).join (.seam s t true)
          (hy.map east (Edge.eastE s)),?_⟩
  have k := ((List.reverse_perm (x.map east)).append_right (v.map west ++ y.map east)).append_left
    (u.map west)
  simp only [List.append_assoc] at *
  exact k.trans (by simpa only [List.append_assoc] using joinperm hs ht)

theorem seqRight {s t : Shape} (a : Rows s) (b : Ends t) : Ends (seq s t) := by
  obtain ⟨u,v,hu,hv,hs⟩ := a
  obtain ⟨x,y,hx,hy,ht⟩ := b
  refine ⟨_,_,((hu.map west (Edge.westE t)).join (.seam s t false)
          (hx.map east (Edge.eastE s))).join (.symm (.seam s t true))
          (hv.map west (Edge.westE t)).rev,hy.map east (Edge.eastE s),?_⟩
  have k := ((List.reverse_perm (v.map west)).append_right (y.map east)).append_left
    (u.map west ++ x.map east)
  simp only [List.append_assoc] at *
  exact k.trans (by simpa only [List.append_assoc] using joinperm hs ht)

theorem seqAcross {s t : Shape} (a : Across s) (b : Across t) : Ends (seq s t) := by
  obtain ⟨u,hu,hs⟩ := a false false
  obtain ⟨v,hv,ht⟩ := b true true
  exact ⟨_,_,hu.map west (Edge.westE t),hv.map east (Edge.eastE s),
    (hs.map west).append (ht.map east)⟩

private theorem framed (a b : List Node) (i j : Bool) :
    (a ++ [gate i] ++ b ++ [gate j]).Perm ([gate i,gate j] ++ (a ++ b)) := by
  have h := ((List.perm_append_comm (l₁:=a) (l₂:=[gate i])).append_right b).append_right
     [gate j]
  have k := (List.perm_append_comm (l₁:=a ++ b) (l₂:=[gate j])).append_left [gate i]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h k ⊢
  exact h.trans k

private theorem gates {s a b} (p : (a ++ b : List Node).Perm (sites s)) :
    (a.map inside ++ [gate false] ++ b.map inside ++ [gate true]).Perm (sites (window s)) := by
  apply (framed _ _ _ _).trans
  simpa only [List.map_append, sites] using (p.map inside).append_left [gate false,gate true]

theorem winRows {s : Shape} (a : Rows s) : Rows (window s) := by
  obtain ⟨x,y,hx,hy,hp⟩ := a
  refine ⟨_,_,hx.map inside Edge.insideE,
      ((Walk.one (gate false)).join (.gateE s false) (hy.map inside Edge.insideE)).join
       (.symm (.gateE s true)) (Walk.one (gate true)),?_⟩
  simpa only [List.append_assoc] using gates hp

theorem winEnds {s : Shape} (a : Ends s) : Ends (window s) := by
  obtain ⟨x,y,hx,hy,hp⟩ := a
  refine ⟨_,_,(hx.map inside Edge.insideE).join
       (.symm (.gateE s false)) (Walk.one (gate false)),
      (hy.map inside Edge.insideE).join
       (.symm (.gateE s true)) (Walk.one (gate true)),?_⟩
  simpa only [List.append_assoc] using gates hp

theorem winAcross {s : Shape} (a : Across s) : Across (window s) := by
  intro i j
  obtain ⟨x,hx,hp⟩ := a i (!j)
  have e : Edge (window s) (gate (!j)) (gate j) := by
    cases j
    · exact (Edge.cross s).symm
    · exact Edge.cross s
  refine ⟨_,((hx.map inside Edge.insideE).join
      (.symm (.gateE s (!j))) (Walk.one (gate (!j)))).join e (Walk.one (gate j)),?_⟩
  have k : ([gate (!j),gate j] : List Node).Perm [gate false,gate true] := by
    cases j
    · exact .swap _ _ _
    · exact .refl _
  have l := framed (x.map inside) [] (!j) j
  simp only [List.append_nil] at l
  exact l.trans (k.append (hp.map inside))

theorem allCovers {s : Shape} (v : valid s) :
    Rows s ∧ (exceptional s = false → Ends s) ∧ (exceptional s = true → Across s) := by
  induction s with
  | terminal =>
    refine ⟨⟨_,_,.one _,.one _,.refl _⟩,?_,?_⟩
    · simp [exceptional]
    · intro _ i j
      exact ⟨_,(Walk.one _).join Edge.rung (.one _),.refl _⟩
  | window s h =>
    obtain ⟨r,e,a⟩ := h v
    exact ⟨winRows r,fun l => winEnds (e l),fun l => winAcross (a l)⟩
  | exchange s h =>
    obtain ⟨⟨u,w,hu,hw,hp⟩,e,a⟩ := h v
    refine ⟨⟨_,_,hw.map id Edge.mirror,hu.map id Edge.mirror,?_⟩,?_,?_⟩
    · simpa only [List.map_id] using
        (List.perm_append_comm (l₁:=w) (l₂:=u)).trans hp
    · intro l
      obtain ⟨x,y,hx,hy,k⟩ := e l
      refine ⟨_,_,hx.rev.map id Edge.mirror,hy.rev.map id Edge.mirror,?_⟩
      simpa only [List.map_id] using
        ((List.reverse_perm x).append (List.reverse_perm y)).trans k
    · intro l i j
      obtain ⟨x,hx,k⟩ := a l j i
      refine ⟨_,hx.rev.map id Edge.mirror,?_⟩
      simpa only [List.map_id] using (List.reverse_perm x).trans k
  | pinch s h =>
    obtain ⟨⟨u,w,hu,hw,hp⟩,e,_⟩ := h v.1
    obtain ⟨x,y,hx,hy,k⟩ := e v.2
    refine ⟨⟨_,_,hx.map id Edge.transposed,hy.map id Edge.transposed,?_⟩,?_,?_⟩
    · simpa only [List.map_id] using k
    · intro _
      refine ⟨_,_,hu.map id Edge.transposed,hw.map id Edge.transposed,?_⟩
      simpa only [List.map_id] using hp
    · simp [exceptional]
  | seq s t hs ht =>
    obtain ⟨rs,es,cs⟩ := hs v.1
    obtain ⟨rt,et,ct⟩ := ht v.2
    refine ⟨seqRows rs rt,?_,by simp [exceptional]⟩
    intro _
    cases e : exceptional s with
    | false => exact seqLeft (es e) rt
    | true =>
      cases f : exceptional t with
      | false => exact seqRight rs (et f)
      | true => exact seqAcross (cs e) (ct f)

theorem distinctSites (s : Shape) : (sites s).Nodup := by
  induction s with
  | terminal => simp [sites]
  | exchange s hs | pinch s hs => exact hs
  | window s hs =>
    simp only [sites,List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨by simp,?_,?_⟩
    · simpa [List.Nodup] using hs
    · simp
  | seq s t hs ht =>
    simp only [sites,List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · simpa [List.Nodup] using hs
    · simpa [List.Nodup] using ht
    · simp

theorem rowWitness {s : Shape} (v : valid s) :
    ∃ a b, Walk s (port s false false) (port s false true) a ∧
      Walk s (port s true false) (port s true true) b ∧
      (a ++ b).Perm (sites s) ∧ (a ++ b).Nodup := by
  obtain ⟨a,b,u,w,h⟩ := (allCovers v).1
  exact ⟨a,b,u,w,h,h.nodup_iff.mpr (distinctSites s)⟩

theorem endWitness {s : Shape} (v : valid s) (e : exceptional s = false) :
    ∃ a b, Walk s (port s false false) (port s true false) a ∧
      Walk s (port s false true) (port s true true) b ∧
      (a ++ b).Perm (sites s) ∧ (a ++ b).Nodup := by
  obtain ⟨a,b,u,w,h⟩ := (allCovers v).2.1 e
  exact ⟨a,b,u,w,h,h.nodup_iff.mpr (distinctSites s)⟩

end WindowPaths

#print axioms WindowPaths.allCovers
#print axioms WindowPaths.distinctSites
#print axioms WindowPaths.rowWitness
#print axioms WindowPaths.endWitness
