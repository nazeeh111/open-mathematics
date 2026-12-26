import SweepTiles
import ClockRestriction

namespace Morgan.Sweep
open Disk

variable {o : Outline} {E W A B : List Cut} {y : Nat → Nat} {r u v : Port} {t : Int}

/-- The total on a boundary arc is an ordinary prefix difference. -/
def fee (o : Outline) (W : List Cut) (q : Price) (x : Nat) :=
  q (clock o W (x+1)) (letter o x)

def owed (o : Outline) (W : List Cut) (q : Price) (c : Cut) :=
  total (fee o W q) c.b - total (fee o W q) c.a

structure Scene (o : Outline) (W : List Cut) (y : Nat → Nat) (A : List Cut) : Prop where
  present : ∀ c ∈ A, c ∈ W
  order : ∀ r : Port, r.c ∈ A → Ordered y (r.g o)

structure Ready (o : Outline) (r : Port) (A : List Cut) : Prop where
  good : Good o r.c
  region : Region o r.c A
  timed : ∀ {W y t}, Scene o W y A → Timed o W A t r.c →
    ∃ L : List Record, ∀ (p : Meter) (q : Price), Law y p →
      bill L (price p q) + back o (p t) r ≤ owed o W q r.c

theorem scene (s : Slots o) (m : Mesh o E) (w : Measured o E W y) : Scene o W y E :=
  ⟨fun _ h => w.all h,fun _ h => ordered_port s m w h⟩

theorem narrow (s : Scene o W y A) (sub : B ⊆ A) : Scene o W y B :=
  ⟨fun _ h => s.present _ (sub h),fun _ h => s.order _ (sub h)⟩

theorem payment {p : Meter} (s : Scene o W y A) (mem : r.c ∈ A) (law : Law y p) :
    face o (p (t+tick o W r.c)) r + back o (p t) r ≤ 0 := by
  have h := advance o (s.present _ mem)
  have g := s.order r mem
  unfold face back Port.use
  cases e : o.pos r.c.a
  · simp only [e,Bool.false_eq_true,if_false] at h
    exact law g (by omega)
  · simp only [e,if_true] at h
    rw [Int.add_comm]
    exact law g (by omega)

theorem bud (g : Good o r.c) (b : r.c.b = r.c.a+1)
    (tile : Tile) (costs : ∀ p q, cost tile p q = face o p r + q (letter o r.c.a)) :
    Ready o r [r.c] := by
  refine ⟨g,singleton g b,?_⟩
  intro W y t scene' ht
  let x := t + tick o W r.c
  have body := peel ht (by simp)
  have eq : clock o W (r.c.a+1) = x :=
    local_time body (Nat.le_refl _) g.lt (by simp)
  refine ⟨[(x,tile)],?_⟩
  intro p q h
  have hp := payment (r := r) (t := t) scene' List.mem_cons_self h
  have f : fee o W q r.c.a = q x (letter o r.c.a) := by unfold fee; rw [eq]
  simp only [bill_cons,bill_nil,price,costs,owed,b,total_step,f]
  unfold x at *
  try dsimp only
  omega

def halves (c d : Cut) (f : Nat → Int) : Int :=
  (if c.a = d.a then 0 else f c.a) + (if d.b = c.b then 0 else f d.b)

theorem oneChild (g : Good o r.c) (a : Ready o u A)
    (inc : fits r.c.a r.c.b u.c) (ll : u.c.a ≤ r.c.a+1) (rr : r.c.b ≤ u.c.b+1)
    (ne : u.c.a > r.c.a ∨ u.c.b < r.c.b)
    (tile : Tile) (costs : ∀ p q, cost tile p q = face o p r + back o p u +
      halves r.c u.c (fun i => q (letter o i))) : Ready o r (r.c::A) := by
  refine ⟨g,extend g a.region inc ll rr,?_⟩
  intro W y t s ht
  let x := t + tick o W r.c
  have b := peel ht (drop_root a.region ne)
  have sub : A ⊆ r.c::A := fun _ hh => List.mem_cons_of_mem _ hh
  obtain ⟨L,hL⟩ := a.timed (narrow s sub) (inner_time b inc)
  refine ⟨(x,tile)::L,?_⟩
  intro p q h
  have hp := payment (r := r) (t := t) s List.mem_cons_self h
  have hc := hL p q h
  have val : owed o W q r.c = owed o W q u.c +
      halves r.c u.c (fun i => q x (letter o i)) := by
    have left : total (fee o W q) u.c.a = total (fee o W q) r.c.a +
        (if r.c.a = u.c.a then 0 else q x (letter o r.c.a)) := by
      split
      next e => simp [e]
      next e =>
        have k : u.c.a = r.c.a+1 := by unfold fits at inc; omega
        have ev : clock o W (r.c.a+1) = x := by
          apply local_time b (Nat.le_refl _) g.lt
          intro d m
          have := (a.region.span d m).1
          exact .inl (by omega)
        rw [k,total_step]
        unfold fee
        rw [ev]
    have right : total (fee o W q) r.c.b = total (fee o W q) u.c.b +
        (if u.c.b = r.c.b then 0 else q x (letter o u.c.b)) := by
      split
      next e => simp [e]
      next e =>
        have k : r.c.b = u.c.b+1 := by unfold fits at inc; omega
        have ev : clock o W (u.c.b+1) = x := by
          have ng := g.lt
          apply local_time b (by omega) (by omega)
          exact fun d m => .inr (a.region.span d m).2
        rw [k,total_step]
        unfold fee
        rw [ev]
    unfold owed halves
    dsimp only
    omega
  rw [bill_cons,price,costs,val]
  unfold x at *
  try dsimp only
  omega

inductive Place (c d e : Cut) (z : Nat) : Prop where
  | left : z = c.a → d.a = z+1 → d.b = e.a → e.b = c.b → Place c d e z
  | middle : d.a = c.a → d.b = z → e.a = z+1 → e.b = c.b → Place c d e z
  | right : d.a = c.a → d.b = e.a → e.b = z → c.b = z+1 → Place c d e z

theorem twoChildren (g : Good o r.c) (a : Ready o u A) (b : Ready o v B)
    (z : Nat) (site : Place r.c u.c v.c z)
    (tile : Tile) (costs : ∀ p q, cost tile p q =
      face o p r + back o p u + back o p v + q (letter o z)) :
    Ready o r (r.c::(A++B)) := by
  have ul := a.good.lt
  have vl := b.good.lt
  have j : Branch r.c u.c v.c := by
    cases site <;> constructor <;> try unfold fits
    all_goals omega
  refine ⟨g,join g a.region b.region j,?_⟩
  intro W y t s ht
  let x := t + tick o W r.c
  have fresh : r.c ∉ A++B := by
    intro m
    rcases List.mem_append.mp m with m|m
    · exact drop_root a.region (by cases site <;> omega) m
    exact drop_root b.region (by cases site <;> omega) m
  have body := peel ht fresh
  have ev : clock o W (z+1) = x := by
    apply gap_time body a.region b.region <;> cases site <;> omega
  have sa : A ⊆ r.c::(A++B) :=
    fun _ m => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m))
  have sb : B ⊆ r.c::(A++B) :=
    fun _ m => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr m))
  obtain ⟨L,hL⟩ := a.timed (narrow s sa) (on_left body j b.region)
  obtain ⟨K,hK⟩ := b.timed (narrow s sb) (on_right body j a.region)
  refine ⟨(x,tile)::(L++K),?_⟩
  intro p q h
  have hp := payment (r := r) (t := t) s List.mem_cons_self h
  have h1 := hL p q h
  have h2 := hK p q h
  have f : fee o W q z = q x (letter o z) := by unfold fee; rw [ev]
  have val : owed o W q r.c = owed o W q u.c + owed o W q v.c + q x (letter o z) := by
    unfold owed
    cases site with
    | left e0 e1 e2 e3 => rw [e1,e2,e3,← e0,total_step,f]; omega
    | middle e0 e1 e2 e3 => rw [e0,e1,e2,e3,total_step,f]; omega
    | right e0 e1 e2 e3 => rw [e0,e1,e2,e3,total_step,f]; omega
  rw [bill_cons,bill_append,price,costs,val]
  unfold x at *
  try dsimp only
  omega
end Morgan.Sweep
