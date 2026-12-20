import Split

/-!
Parity of nonzero local coordinates equals edge-count parity.
The edge and vertex enumerations must each list their objects once.
-/
namespace Quartic.System
noncomputable section
open Classical

variable {V E : Type} {G : System V E} {vs : List V}

private def score {X : Type} (L : List X) (f : X → Nat) := (L.map f).sum

private theorem equalSum {X : Type} (L : List X) {a b : X → Nat}
    (eq : ∀ v, a v = b v) : score L a = score L b := by rw [funext eq]

private theorem addSum {X : Type} (L : List X) (a b : X → Nat) :
    score L (fun x => a x + b x) = score L a + score L b := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [score,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem swapSum {X Y : Type} (L : List X) (M : List Y) (f : X → Y → Nat) :
    score L (fun v => score M (f v)) = score M (fun e => score L (fun v => f v e)) := by
  induction L with
  | nil =>
    have z : score M (fun _ => 0) = 0 := by
      induction M with
      | nil => rfl
      | cons i M ih => simpa only [score,List.map_cons,List.sum_cons,Nat.zero_add] using ih
    exact z.symm
  | cons v L ih =>
    change score M (f v) + score L (fun u => score M (f u)) =
      score M (fun e => f v e + score L (fun u => f u e))
    rw [ih,addSum M (f v) (fun e => score L (fun u => f u e))]

private theorem exactly {X : Type} (L : List X) (nd : L.Nodup) (t : X) (w : X → Nat) :
    score L (fun x => if x = t then w x else 0) = if t ∈ L then w t else 0 := by
  induction L with
  | nil => simp [score]
  | cons u L ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
    change (if u = t then w u else 0) + score L (fun x => if x = t then w x else 0) = _
    rw [ih unique]
    by_cases h : u = t
    · subst u
      simp [absent]
    · simp [h,Ne.symm h]

private def slotWeight (G : System V E) (x : Chain E) (v : V) (e : E) :=
  if G.Meets v e then (x e).toNat else 0

private theorem countV (g : G.Graph) (l : Listing vs) (x : Chain E) (e : E) :
    score vs (fun v => slotWeight G x v e) = 2*(x e).toNat := by
  obtain ⟨v,i,eq⟩ := g.covers e
  obtain ⟨w,neq,ends⟩ := g.other v i
  rw [eq] at ends
  have val (a : V) : slotWeight G x a e =
      (if a = v then (x e).toNat else 0) + (if a = w then (x e).toNat else 0) := by
    unfold slotWeight
    rw [ends]
    by_cases u : a = v
    · subst a; simp [Ne.symm neq]
    · simp [u]
  rw [equalSum vs val,
    addSum vs (fun a => if a = v then (x e).toNat else 0)
      (fun a => if a = w then (x e).toNat else 0),
    exactly vs l.once v (fun _ => (x e).toNat),
    exactly vs l.once w (fun _ => (x e).toNat),
    ite_eq_left (l.all v), ite_eq_left (l.all w)]
  omega

private theorem countE (g : G.Graph) (nd : G.edges.Nodup) (x : Chain E) (v : V) :
    score G.edges (slotWeight G x v) = G.degree x v := by
  let term (i : Fin 4) := fun e => if e = G.slot v i then (x e).toNat else 0
  have val (e : E) : slotWeight G x v e =
      (term 0 e + term 1 e) + (term 2 e + term 3 e) := by
    by_cases meet : G.Meets v e
    · obtain ⟨i,rfl⟩ := meet
      have inject (j : Fin 4) : G.slot v i = G.slot v j ↔ i = j :=
        ⟨g.injective v i j,congrArg (G.slot v)⟩
      have yes : G.Meets v (G.slot v i) := ⟨i,rfl⟩
      simp only [slotWeight,ite_eq_left yes,term,inject]
      exact (show ∀ i : Fin 4, ∀ b : Bool, b.toNat =
        ((if i=0 then b.toNat else 0) + (if i=1 then b.toNat else 0)) +
        ((if i=2 then b.toNat else 0) + (if i=3 then b.toNat else 0))
        by decide) _ _
    · have no (i : Fin 4) : e ≠ G.slot v i := fun t => meet ⟨i,t.symm⟩
      simp [slotWeight,meet,term,no]
  have val1 (i : Fin 4) : score G.edges (term i) = (x (G.slot v i)).toNat := by
    unfold term
    rw [exactly G.edges nd (G.slot v i) (fun e => (x e).toNat),ite_eq_left (G.covers _)]
  rw [equalSum G.edges val, addSum G.edges (fun e => term 0 e + term 1 e)
    (fun e => term 2 e + term 3 e), addSum G.edges (term 0) (term 1),
    addSum G.edges (term 2) (term 3),val1,val1,val1,val1]
  exact (show ∀ a b c d : Bool, a.toNat+b.toNat+(c.toNat+d.toNat) =
    ([a,b,c,d].filter id).length by decide) _ _ _ _

theorem handshaking (g : G.Graph) (l : Listing vs) (nd : G.edges.Nodup) (x : Chain E) :
    (vs.map (G.degree x)).sum = 2 * weight G.edges x := by
  change score vs (G.degree x) = _
  rw [← equalSum vs (countE g nd x), swapSum vs G.edges (slotWeight G x),
      equalSum G.edges (countV g l x)]
  generalize G.edges = L
  clear nd
  induction L with
  | nil => simp [weight,score]
  | cons e L ih =>
    cases h : x e <;> simp [weight,score,h] at ih ⊢ <;> omega

def supportBit (G : System V E) (x : Chain E) (v : V) :=
   (G.atSite x v).1 || (G.atSite x v).2

private theorem sumDegree (x : Chain E) (ex : G.Even x) (L : List V) :
    (L.map (G.degree x)).sum % 4 = 2*(BitSum (G.supportBit x) L).toNat := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have c : G.degree x v % 4 = 2*(G.supportBit x v).toNat :=
      (show ∀ a b c d : Bool, even4 a b c d = false →
        ([a,b,c,d].filter id).length % 4 =
          2*((coords a b c).1 || (coords a b c).2).toNat by decide) _ _ _ _ (ex v)
    rw [List.map_cons,List.sum_cons,BitSum]
    cases e : G.supportBit x v <;> cases f : BitSum (G.supportBit x) L <;>
      simp [e,f] at c ih ⊢ <;> omega

theorem edgeParity (g : G.Graph) (l : Listing vs) (nd : G.edges.Nodup)
    (x : Chain E) (ex : G.Even x) :
    BitSum (G.supportBit x) vs = decide (weight G.edges x % 2 = 1) := by
  have eq := sumDegree x ex vs
  rw [handshaking g l nd] at eq
  cases f : BitSum (G.supportBit x) vs <;> simp [f] at eq ⊢ <;> omega

theorem weightLinear (L : List E) : AdditiveOn G.Even (fun x => decide (weight L x % 2 = 1)) := by
  have eq (x : Chain E) : decide (weight L x % 2 = 1) = BitSum x L := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [BitSum,← ih]
      have cnt : weight (e::L) x = weight L x + (x e).toNat := by
        cases q : x e <;> simp [weight,q]
      have flip : ∀ m : Nat, ∀ b : Bool, decide ((m + b.toNat)%2 = 1) =
          (b ^^ decide (m%2 = 1)) := by
        intro m b
        by_cases hm : m%2 = 1
        · have n : (m+1)%2 ≠ 1 := by omega
          cases b <;> simp [hm,n]
        · have n : (m+1)%2 = 1 := by omega
          cases b <;> simp [hm,n]
      rw [cnt,flip]
  intro x y _ _
  simp only [eq]
  clear eq
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [BitSum,ih]
    exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))
      by decide) _ _ _ _

theorem evenCycles (g : G.Graph) (l : Listing vs) (nd : G.edges.Nodup)
    (p : V → Bool) (split : G.Split p (fun x => BitSum (G.supportBit x) vs)) :
    G.CyclePartition (fun x => decide (weight G.edges x % 2 = 1)) total := by
  refine cyclesOfSplit l g (weightLinear G.edges) (p:=p) ?_
  intro b x ex nil
  change decide (weight G.edges x % 2 = 1) = false
  rw [← edgeParity g l nd x ex]
  exact split b x ex nil

end
end Quartic.System
