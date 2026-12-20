import Std

/-! A row records the horizontal edges of one cycle and the numbers
of internal edges of each column used by it. Rows may have no
horizontal edges. No bound on the number of rows or column sizes. -/
namespace Removal.Project

structure Row where
  a : Fin 5 → Bool
  b : Fin 5 → Bool
  inside : Fin 5 → Nat

def sa (i : Fin 5) (r : Row) := (r.a (i+4)).toNat + (r.a i).toNat
def sb (i : Fin 5) (r : Row) := (r.b (i+3)).toNat + (r.b i).toNat
def count (f : Row → Nat) (L : List Row) := (L.map f).sum

theorem countAdd (L : List Row) (f g : Row → Nat) :
    count (fun r => f r + g r) L = count f L + count g L := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    unfold count at *
    simp only [List.map_cons,List.sum_cons] at *
    omega

theorem detects (i : Fin 5) (L : List Row)
    (h : count (fun r => r.inside i) L % 2 = 1) :
    ∃ r ∈ L, r.inside i % 2 = 1 := by
  induction L with
  | nil => simp [count] at h
  | cons r L ih =>
    by_cases a : r.inside i % 2 = 1
    · exact ⟨r,List.mem_cons_self,a⟩
    · change (r.inside i + count (fun s => s.inside i) L) % 2 = 1 at h
      obtain ⟨s,q,e⟩ := ih (by omega)
      exact ⟨s,List.mem_cons_of_mem _ q,e⟩

private theorem lowerBound (f : Row → Nat) (L : List Row) (r : Row) (u : r ∈ L) :
    f r ≤ count f L := by
  induction L with
  | nil => simp at u
  | cons a L ih =>
    change f r ≤ f a + count f L
    rcases List.mem_cons.mp u with e|m
    · subst a; omega
    · have := ih m; omega

private theorem atMost (f : Row → Nat) (L : List Row)
    (cap : count f L ≤ 2) (hit : ∃ r ∈ L, f r = 1) :
    ∀ r ∈ L, f r ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change f a + count f L ≤ 2 at cap
    have lower (r : Row) (u : r ∈ L) : f r ≤ count f L := by
      exact lowerBound f L r u
    obtain ⟨r,p,h⟩ := hit
    rcases List.mem_cons.mp p with e|t
    · subst r
      intro s m
      rcases List.mem_cons.mp m with u|u
      · subst s; omega
      · have := lower s u; omega
    · have := lower r t
      intro s m
      rcases List.mem_cons.mp m with u|u
      · subst s; omega
      · exact ih (by omega) ⟨r,t,h⟩ s u

structure Cover (L : List Row) : Prop where
  onceA : ∀ i, count (fun r => (r.a i).toNat) L = 1
  onceB : ∀ i, count (fun r => (r.b i).toNat) L = 1
  odd : ∀ i, count (fun r => r.inside i) L % 2 = 1
  evenCut : ∀ r ∈ L, ∀ i, (sa i r + sb i r) % 2 = 0
  through : ∀ r ∈ L, ∀ i, r.inside i % 2 = 1 → sa i r = 1 ∧ sb i r = 1

theorem column {L : List Row} (c : Cover L) {r : Row} (m : r ∈ L) (i : Fin 5) :
    sa i r = sb i r ∧ sa i r ≤ 1 := by
  obtain ⟨s,t,u⟩ := detects i L (c.odd i)
  obtain ⟨a,b⟩ := c.through s t i u
  have A : count (sa i) L ≤ 2 := by unfold sa; rw [countAdd,c.onceA,c.onceA]; decide
  have B : count (sb i) L ≤ 2 := by unfold sb; rw [countAdd,c.onceB,c.onceB]; decide
  have h := atMost _ L A ⟨s,t,a⟩ r m
  have k := atMost _ L B ⟨s,t,b⟩ r m
  have := c.evenCut r m i
  omega

def numA (r : Row) := (r.a 0).toNat + (r.a 1).toNat + (r.a 2).toNat +
                      (r.a 3).toNat + (r.a 4).toNat

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem rowEven {L : List Row} (c : Cover L) {r : Row} (m : r ∈ L) :
    numA r % 2 = 0 := by
  let t (u v : Bool) := u.toNat + v.toNat
  have step : ∀ a b c d e f g k l m : Bool,
      (t e a = t l f ∧ t e a ≤ 1) →
      (t a b = t m g ∧ t a b ≤ 1) →
      (t b c = t f k ∧ t b c ≤ 1) →
      (t c d = t g l ∧ t c d ≤ 1) →
      (t d e = t k m ∧ t d e ≤ 1) →
      (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat) % 2 = 0 := by
    unfold t
    decide
  exact step (r.a 0) (r.a 1) (r.a 2) (r.a 3) (r.a 4)
    (r.b 0) (r.b 1) (r.b 2) (r.b 3) (r.b 4)
    (column c m 0) (column c m 1) (column c m 2) (column c m 3) (column c m 4)

theorem noCover (L : List Row) : ¬ Cover L := by
  intro c
  have even (M : List Row) (sub : ∀ r ∈ M, r ∈ L) : count numA M % 2 = 0 := by
    induction M with
    | nil => rfl
    | cons a M ih =>
      have p := rowEven c (sub a List.mem_cons_self)
      have q := ih (fun r m => sub r (List.mem_cons_of_mem _ m))
      change (numA a + count numA M) % 2 = 0
      omega
  have e := even L (fun _ m => m)
  have o : count numA L = 5 := by
    unfold numA
    simp only [countAdd,c.onceA]
  rw [o] at e
  contradiction

end Removal.Project
