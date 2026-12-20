import Sieve

/-! A complementary-pair sieve. The count is over ordered pairs of cuts. -/

namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section
variable {V E : Type} {G : System V E}

def splits (m : Chain E) (x u : Label G) : Prop :=
  u.a = meet m x.a ∧ u.b = meet m x.b

private theorem splitting (m : Chain E) (x u : Label G) :
    splits m x u ↔ vanishes (neg m) u ∧ vanishes m (merge u x) := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro i hi
      cases t : m i <;> simp [neg,t,meet,a,b] at hi ⊢
    · intro i hi
      simp [meet,merge,a,b,hi,plus]
  · rintro ⟨r,s⟩
    have both (i : E) : u.a i = meet m x.a i ∧ u.b i = meet m x.b i := by
      cases t : m i with
      | false => simpa [meet,t] using r i (by simp [neg,t])
      | true =>
        obtain ⟨a,b⟩ := s i t
        simp [merge,plus] at a b
        simp [meet,t,a,b]
    exact ⟨funext (fun i => (both i).1),funext (fun i => (both i).2)⟩

theorem splitCount {L : List (Label G)} (l : Listing L) (m : Chain E) (x : Label G) :
    Z L (fun u => ind (splits m x u)) = ind (valid m x) := by
  by_cases a : valid m x
  · let y : Label G := ⟨meet m x.a,meet m x.b,a.1,a.2⟩
    have s (u : Label G) : splits m x u ↔ u = y := by
      constructor
      · rintro ⟨p,q⟩
        exact same (congrFun p) (congrFun q)
      · rintro rfl
        exact ⟨rfl,rfl⟩
    simp only [s]
    rw [zOne l]
    exact (show ind (valid m x) = 1 by simp [ind,a]).symm
  · have s (u : Label G) : ¬ splits m x u := by
      rintro ⟨p,q⟩
      exact a ⟨p ▸ u.l,q ▸ u.r⟩
    simp [ind,a,s,zempty]

theorem product {L : List (Label G)} (l : Listing L) (m : Chain E) :
    Z L (fun x => ind (valid m x)) = num L (neg m) * num L m := by
  calc
    _ = Z L (fun x => Z L (fun u => ind (splits m x u))) :=
        zeq L (fun x => (splitCount l m x).symm)
    _ = Z L (fun u => Z L (fun x => ind (splits m x u))) :=
        zswap L L (fun x u => ind (splits m x u))
    _ = Z L (fun u => ind (vanishes (neg m) u) * num L m) := by
      apply zeq
      intro u
      have h (x : Label G) : ind (splits m x u) =
          ind (vanishes (neg m) u) * ind (vanishes m (merge u x)) := by
        by_cases v : vanishes (neg m) u <;> simp [ind,splitting,v]
      rw [zeq L h,zmul]
      unfold num
      rw [zchange l (merge u) (merge u) (undo u) (undo u) (fun x => ind (vanishes m x))]
    _ = _ := zright L _ _

def properCount (L : List (Label G)) : Int := Z L (fun x => ind (proper x))

theorem sieve (l : Listing G.edges) {L : List (Label G)}
    {ms : List (Chain E)} (a : Listing ms) :
    Z ms (fun s => phase G.edges s * num L s) = properCount L := by
  unfold num properCount
  calc
    _ = Z ms (fun s => Z L (fun x => phase G.edges s * ind (vanishes s x))) :=
        zeq _ (fun _ => (zmul _ _ _).symm)
    _ = _ := by
      rw [zswap ms L (fun s x => phase G.edges s * ind (vanishes s x))]
      exact zeq _ (singletonSum a l)

theorem phasePair (p : BitSum total G.edges = false) (s : Chain E) :
    phase G.edges (neg s) = phase G.edges s := by
  have h : neg s = plus total s := by
    funext i
    cases hs : s i <;> simp [neg,plus,total,hs]
  simp [phase,h,addSum,p]

theorem noCount (g : G.Graph) (l : Listing G.edges)
    {L : List (Label G)} (k : Listing L) {ms : List (Chain E)} (a : Listing ms)
    (miss : ¬ G.CyclePartition (fun s => BitSum s G.edges) total) :
    Z ms (fun s => phase G.edges s * (num L (neg s) * num L s)) = 0 := by
  calc
    _ = Z ms (fun s => Z L (fun x => phase G.edges s * ind (valid s x))) := by
      apply zeq
      intro s
      rw [zmul,product k]
    _ = Z L (fun _ => 0) := by
      rw [zswap ms L (fun s x => phase G.edges s * ind (valid s x))]
      exact zeq _ (vanishSum g l a miss)
    _ = 0 := zempty L

private theorem reduce (z x y : Int) (a : 3 ∣ x-1) (b : 3 ∣ y-1) :
    9 ∣ z*(x*y) + z + -(z*x + z*y) := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  exact ⟨z*r*s,by grind⟩

/-- For any complete duplicate-free listings of binary edge masks
and ordered cut pairs, a nonempty even-sized edge set in a quartic
graph has an even-cycle partition if the number of pairs covering all
edges is not divisible by nine. -/
theorem nine (g : G.Graph) (l : Listing G.edges) (e : E)
    (p : BitSum total G.edges = false) {ms : List (Chain E)} (a : Listing ms)
    {L : List (Label G)} (k : Listing L) (h : ¬ 9 ∣ properCount L) :
    G.CyclePartition (fun s => BitSum s G.edges) total := by
  apply Classical.byContradiction
  intro miss
  have c : ∀ s : Chain E, neg (neg s) = s := fun s =>
    funext fun i => by simp [neg]
  have rev : Z ms (fun s => phase G.edges s * num L (neg s)) = properCount L := by
    have b := zchange a neg neg c c (fun s => phase G.edges s * num L s)
    simp only [phasePair p] at b
    exact b.trans (sieve l a)
  have z := zdvd ms _ (fun s => reduce (phase G.edges s) _ _
    (modThree k (neg s)) (modThree k s))
  rw [zadd,zadd,zneg,zadd,signSum l e a,noCount g l k a miss,rev,sieve l a] at z
  apply h
  omega

end
end Quartic.Counting
