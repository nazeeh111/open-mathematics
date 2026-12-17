import Enumerate

/-! A sufficient condition for all even signings. The distinguished-edge
recursion uses integer sums only. The column cancellation below uses the
same list of masks for every ambient subgraph. -/

namespace Quartic.Cumulants
open _root_.Quartic.System _root_.Quartic.Counting
open Classical
noncomputable section

variable {V E : Type} {G : System V E}
variable {xs : List (Chain E)} {e : E} {m s a : Chain E}

def Selected (G : System V E) (e : E) (m s : Chain E) : Prop :=
  G.Even s ∧ s e = true ∧ Within s m

private theorem smaller (G : System V E) {a m : Chain E} (p : Within a m) (d : a ≠ m) :
    weight G.edges a < weight G.edges m := by
  have eq : (fun i => a i && m i) = a := by
    funext i
    cases h : a i with
    | false => rfl
    | true => simp [p i h]
  have sub : (G.edges.filter a).Sublist (G.edges.filter m) := by
    have same : (G.edges.filter m).filter a = G.edges.filter a :=
      List.filter_filter.trans (congrArg (fun f => G.edges.filter f) eq)
    rw [← same]
    exact List.filter_sublist
  refine Nat.lt_of_le_of_ne sub.length_le fun w => d ?_
  have same := sub.eq_of_length_le (Nat.le_of_eq w.symm)
  exact funext fun i => Bool.eq_iff_iff.mpr ⟨p i,fun q =>
    (List.mem_filter.mp (show i ∈ G.edges.filter a by
      rw [same]; exact List.mem_filter.mpr ⟨G.covers i,q⟩)).2⟩

/-- The coefficient on an even edge set containing e. -/
def coeff (G : System V E) (xs : List (Chain E)) (e : E) (m : Chain E) : Int :=
  1 - Z xs (fun a => if _h : Selected G e m a ∧ a ≠ m then coeff G xs e a else 0)
termination_by weight G.edges m
decreasing_by exact smaller G _h.1.2.2 _h.2

def row (G : System V E) (xs : List (Chain E)) (e : E) (s a : Chain E) : Int :=
  if Selected G e s a then coeff G xs e a else 0

theorem rowSum (l : Listing xs) (u : G.Even m) (v : m e = true) :
    Z xs (row G xs e m) = 1 := by
  let f (a : Chain E) := if Selected G e m a ∧ a ≠ m then coeff G xs e a else 0
  have eq : Z xs (row G xs e m) = Z xs f + coeff G xs e m := by
    conv => rhs; rhs; rw [← zAt l m (coeff G xs e)]
    rw [← zadd]
    apply zeq
    intro a
    by_cases d : a = m
    · subst a
      have q : Selected G e m m := ⟨u,v,fun _ h => h⟩
      simp [row,f,q,ind]
    · simp [row,f,d,ind]
  have recEq : coeff G xs e m = 1 - Z xs f := by
    rw [coeff]
    rfl
  omega

def sign (h : Chain E → Bool) (s : Chain E) : Int := if h s then -1 else 1

def term (G : System V E) (xs : List (Chain E)) (e : E) (m : Chain E)
    (h : Chain E → Bool) (s a : Chain E) : Int :=
  if Selected G e m s then sign h s * row G xs e s a else 0

private theorem chain (q : Selected G e m s) (r : Selected G e s a) :
    Selected G e m a := ⟨r.1,r.2.1,fun i t => q.2.2 i (r.2.2 i t)⟩

private theorem both (p : Within a s) (q : Within s a) : a = s :=
  funext fun i => Bool.eq_iff_iff.mpr ⟨p i,q i⟩

private theorem subXor {r : Chain E} (p : Within a m) (q : Within r m) :
    Within (plus a r) m := by
  intro i t
  cases h : m i with
  | true => rfl
  | false =>
    have x := Bool.eq_false_iff.mpr (fun u => Bool.false_ne_true (h.symm.trans (p i u)))
    have y := Bool.eq_false_iff.mpr (fun u => Bool.false_ne_true (h.symm.trans (q i u)))
    simp [plus,x,y] at t

private theorem opposite {h : Chain E → Bool}
    (add : ∀ a b, h (plus a b) = (h a ^^ h b)) (o : h a = true)
    (s : Chain E) : sign h (plus a s) = -sign h s := by
  unfold sign
  rw [add,o]
  cases h s <;> decide

def firstTerm (G : System V E) (e : E) (m : Chain E)
    (h : Chain E → Bool) (s : Chain E) : Int :=
  if Selected G e m s then sign h s else 0

private theorem firstSum (l : Listing xs) {h : Chain E → Bool}
    (add : ∀ a b, h (plus a b) = (h a ^^ h b)) (j : h m = false)
    (u : G.Even m) (v : m e = true) (bad : ¬ G.Partition h m) :
    Z xs (firstTerm G e m h) = 0 := by
  have ex : ∃ b, G.Even b ∧ Within b m ∧ h b = true := by
    apply Classical.byContradiction
    intro hk
    apply bad
    exact partitionOf u (fun b r p => Bool.eq_false_iff.mpr fun z => hk ⟨b,r,p,z⟩)
  obtain ⟨b,r,p,z⟩ := ex
  have ex' : ∃ t, G.Even t ∧ Within t m ∧ h t = true ∧ t e = false := by
    cases c : b e with
    | false => exact ⟨b,r,p,z,c⟩
    | true => exact ⟨plus b m,G.plusEven r u,subXor p (fun _ t => t),
        by rw [add,z,j]; rfl,by simp [plus,c,v]⟩
  obtain ⟨t,et,pt,ht,te⟩ := ex'
  apply cancel l (plus t) (invert t)
  intro y
  have step (s : Chain E) (q : Selected G e m s) : Selected G e m (plus t s) :=
    ⟨G.plusEven et q.1,by simp [plus,te,q.2.1],subXor pt q.2.2⟩
  have iff : Selected G e m (plus t y) ↔ Selected G e m y :=
    ⟨fun p => invert t y ▸ step _ p,step y⟩
  unfold firstTerm
  simp only [iff,opposite add ht]
  split <;> simp

private theorem colCancel (l : Listing xs) {h : Chain E → Bool}
    (add : ∀ a b, h (plus a b) = (h a ^^ h b))
    {t : Chain E} (et : G.Even t) (pt : Within t m) (ht : h t = true)
    (te : t e = false) (ta : apart a t) :
    Z xs (fun s => term G xs e m h s a) = 0 := by
  apply cancel l (plus t) (invert t)
  intro y
  have step (s : Chain E) (q : Selected G e m s) : Selected G e m (plus t s) :=
    ⟨G.plusEven et q.1,by simp [plus,te,q.2.1],subXor pt q.2.2⟩
  have iff : Selected G e m (plus t y) ↔ Selected G e m y :=
    ⟨fun p => invert t y ▸ step _ p,step y⟩
  have shift (s : Chain E) (q : Selected G e s a) : Selected G e (plus t s) a :=
    ⟨q.1,q.2.1,fun i b => by simp [plus,ta i b,q.2.2 i b]⟩
  have rowEq : Selected G e (plus t y) a ↔ Selected G e y a :=
    ⟨fun q => invert t y ▸ shift _ q,shift y⟩
  unfold term row
  simp only [iff,rowEq,opposite add ht,Int.neg_mul]
  split <;> simp

private theorem colOutside {h : Chain E → Bool} (b : ¬ Selected G e m a) :
    Z xs (fun s => term G xs e m h s a) = 0 := by
  refine (zeq xs (g:=fun _ => 0) ?_).trans (zempty xs)
  intro s
  by_cases q : Selected G e m s
  · have w : ¬Selected G e s a := fun v => b (chain q v)
    simp [term,row,q,w]
  · simp [term,q]

private theorem colSelf (l : Listing xs) {h : Chain E → Bool}
    (j : h m = false) (u : G.Even m) (v : m e = true) :
    Z xs (fun s => term G xs e m h s m) = coeff G xs e m := by
  refine (zeq xs ?_).trans (zAt l m (coeff G xs e))
  intro s
  by_cases q : s = m
  · subst s
    have p : Selected G e m m := ⟨u,v,fun _ v => v⟩
    simp [term,row,sign,ind,p,j]
  · by_cases p : Selected G e m s
    · have r : ¬Selected G e s m := fun t => q (both p.2.2 t.2.2)
      simp [term,row,ind,r,q,p]
    · simp [term,ind,p,q]

private theorem colProper (l : Listing xs) {h : Chain E → Bool}
    (add : ∀ a b, h (plus a b) = (h a ^^ h b)) (j : h m = false)
    (u : G.Even m) (bad : ¬ G.Partition h m)
    (sel : Selected G e m a)
    (ih : h a = false → ¬G.Partition h a → coeff G xs e a = 0) :
    Z xs (fun s => term G xs e m h s a) = 0 := by
  let r := plus a m
  have er : G.Even r := G.plusEven sel.1 u
  have ar : apart a r := fun i p => by simp [r,plus,p,sel.2.2 i p]
  have sub : Within r m := subXor sel.2.2 fun _ v => v
  by_cases odd : ∃ t, G.Even t ∧ Within t r ∧ h t = true
  · obtain ⟨t,et,pt,ht⟩ := odd
    have ta : apart a t := fun i q => Bool.eq_false_iff.mpr fun f =>
      Bool.false_ne_true ((ar i q).symm.trans (pt i f))
    exact colCancel l add et (fun i p => sub i (pt i p)) ht (ta e sel.2.1) ta
  · have bal (t : Chain E) (et : G.Even t) (pt : Within t r) : h t = false :=
      Bool.eq_false_iff.mpr fun q => odd ⟨t,et,pt,q⟩
    have z : h a = false := by
      have hr := bal r er (fun _ q => q)
      unfold r at hr
      rw [add,j,Bool.xor_false] at hr
      exact hr
    have nb : ¬ G.Partition h a := fun y =>
      bad (invert a m ▸ Partition.join ar y (partitionOf er bal))
    have c := ih z nb
    refine (zeq xs (g:=fun _ => 0) ?_).trans (zempty xs)
    intro s
    simp [term,row,c]

theorem obstruction {m : Chain E} (l : Listing xs) {h : Chain E → Bool}
    (add : ∀ a b, h (plus a b) = (h a ^^ h b)) (j : h m = false)
    (u : G.Even m) (v : m e = true) (bad : ¬ G.Partition h m) :
    coeff G xs e m = 0 := by
  let p := term G xs e m h
  have left : Z xs (fun s => Z xs (p s)) = 0 := by
    refine (zeq xs ?_).trans (firstSum l add j u v bad)
    intro s
    change Z xs (fun a => term G xs e m h s a) = firstTerm G e m h s
    by_cases b : Selected G e m s
    · simp only [term,firstTerm,ite_eq_left b]
      rw [zmul,rowSum l b.1 b.2.1,Int.mul_one]
    · simp only [term,firstTerm,ite_eq_right b,zempty]
  have right : Z xs (fun a => Z xs (fun s => p s a)) = coeff G xs e m := by
    refine (zeq xs ?_).trans (zAt l m (coeff G xs e))
    intro a
    by_cases d : a = m
    · subst a
      simp [ind]
      exact colSelf l j u v
    · simp only [ind,ite_eq_right d,Int.zero_mul]
      by_cases b : Selected G e m a
      · exact colProper l add j u bad b (fun y z => obstruction (m:=a) l add y b.1 b.2.1 z)
      · exact colOutside b
  exact right.symm.trans ((zswap xs xs p).symm.trans left)
termination_by weight G.edges m
decreasing_by exact smaller G b.2.2 d

theorem signed (g : G.Graph) (l : Listing xs) (w : Chain E)
    (ev : prodBit G.edges w total = false) (nonzero : coeff G xs e total ≠ 0) :
    G.CyclePartition (prodBit G.edges w) total := by
  apply simplePartition g
  apply Classical.byContradiction
  intro bad
  have add (a b : Chain E) :
      prodBit G.edges w (plus a b) = (prodBit G.edges w a ^^ prodBit G.edges w b) := by
    have eq : meet w (plus a b) = plus (meet w a) (meet w b) := by
      funext i
      simp only [plus,meet]
      cases w i <;> simp
    unfold prodBit
    rw [eq,addSum]
  exact nonzero (obstruction l add ev (fun _ => rfl) rfl bad)

def value (G : System V E) (e : E) : Int := coeff G (masks G.edges) e total

/-- The distinguished-edge test quantifies over all even signings.
The edge masks are supplied internally. -/
theorem strong (g : G.Graph) (l : Listing G.edges) (ne : value G e ≠ 0)
    (w : Chain E) (ev : prodBit G.edges w total = false) :
    G.CyclePartition (prodBit G.edges w) total :=
  signed g (listMasks l) w ev ne

theorem ordinary (g : G.Graph) (l : Listing G.edges) (ne : value G e ≠ 0)
    (ev : G.edges.length % 2 = 0) :
    G.CyclePartition (fun s => BitSum s G.edges) total := by
  have eq : prodBit G.edges total = fun s => BitSum s G.edges := by
    funext s
    have w : meet total s = s := by funext i; simp [meet,total]
    simp [prodBit,w]
  rw [← eq]
  apply strong g l ne
  rw [eq,parityLength]
  have all (xs : List E) : xs.filter total = xs := by
    induction xs with
    | nil => rfl
    | cons e t ih => rw [List.filter_cons,ih]; rfl
  rw [weight,all]
  exact ev

end
end Quartic.Cumulants
