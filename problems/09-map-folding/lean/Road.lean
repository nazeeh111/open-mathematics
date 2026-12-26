import CrossSums

/-! An open subpath of a stack. The length counts edges, so that a
single column is included. Every direction and letter is read locally. -/
namespace Morgan.Bank
open Sweep Comb Arches DiskWords

structure Road where
  len : Nat
  wall : Nat → Bool → Nat
  dir : Nat → Bool

namespace Road

def lo (r : Road) (i : Nat) := min (r.wall i false) (r.wall i true)
def hi (r : Road) (i : Nat) := max (r.wall i false) (r.wall i true)
def contains (r : Road) (i j : Nat) := r.lo i < r.lo j ∧ r.hi j < r.hi i
def root (r : Road) (j : Nat) := ∀ i, i ≤ r.len → ¬r.contains i j
def leaf (r : Road) (j : Nat) := ∀ i, i ≤ r.len → ¬r.contains j i
def face (r : Road) (i : Nat) := decide (r.wall i true < r.wall i false)
def side (r : Road) (i : Nat) := r.dir i == r.face i

def read (r : Road) (i j : Nat) :=
  glyph true (r.dir i) (r.dir j)
    (decide (r.wall i false < r.wall j false) == !r.face i)

def letters (r : Road) (i : Nat) : Nat → Word
  | 0 => []
  | k+1 => r.read i (i+1) :: r.letters (i+1) k

def word (r : Road) := r.letters 0 r.len

structure Good (r : Road) : Prop where
  unique : ∀ {i j a b}, i ≤ r.len → j ≤ r.len → r.wall i a = r.wall j b → i=j ∧ a=b
  seam : ∀ {i j}, i ≤ r.len → j ≤ r.len → i ≠ j →
    Apart (r.wall i false) (r.wall i true) (r.wall j false) (r.wall j true)
  along : ∀ {i j a b}, i < r.len → j < r.len → i%2 = j%2 → (i ≠ j ∨ a ≠ b) →
    Apart (r.wall i a) (r.wall (i+1) a) (r.wall j b) (r.wall (j+1) b)
  flip : ∀ {i}, i < r.len → r.side (i+1) = !r.side i

def Opening (r : Road) := Upper (if r.dir 0 then r.word else 2::r.word)

variable {r : Road} {i j k n : Nat} {a b : Bool}

theorem Good.ne (g : r.Good) (hi : i ≤ r.len) (hj : j ≤ r.len)
    (e : i ≠ j ∨ a ≠ b) : r.wall i a ≠ r.wall j b := by
  intro f
  obtain ⟨u,v⟩ := g.unique hi hj f
  exact e.elim (· u) (· v)

theorem Good.order (g : r.Good) (hi : i ≤ r.len) : r.lo i < r.hi i := by
  have e := g.ne (a:=false) (b:=true) hi hi (.inr (by decide))
  unfold lo Road.hi
  omega

private theorem switchBit (p q a b e : Bool) (u : (q == b) = !(p == a)) :
    glyph true q p ((!e) == !b) = glyph true p q (e == !a) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases e <;> first | rfl | contradiction

theorem Good.backwards (g : r.Good) (l : i < r.len) :
    r.read (i+1) i = r.read i (i+1) := by
  have n := g.ne (a:=false) (b:=false) (i:=i) (j:=i+1) (by omega) l (.inl (by omega))
  have f : decide (r.wall (i+1) false < r.wall i false) =
      !decide (r.wall i false < r.wall (i+1) false) := by
    by_cases h : r.wall i false < r.wall (i+1) false
    · simp [h,show ¬ r.wall (i+1) false < r.wall i false by omega]
    simp [h,show r.wall (i+1) false < r.wall i false by omega]
  have u := g.flip l
  unfold read
  rw [f]
  exact switchBit _ _ _ _ _ u

theorem letters_split (r : Road) (i k n : Nat) :
    r.letters i (k+n) = r.letters i k ++ r.letters (i+k) n := by
  induction k generalizing i with
  | zero => simp [letters]
  | succ k ih => rw [Nat.succ_add,letters,letters,ih]; simp [Nat.add_comm,Nat.add_left_comm]

def front (r : Road) (k : Nat) : Road := ⟨k,r.wall,r.dir⟩
def retreat (r : Road) (k : Nat) : Road :=
  ⟨r.len-k,fun j => r.wall (r.len-j),fun j => r.dir (r.len-j)⟩

theorem Good.front (g : r.Good) (l : k ≤ r.len) : (r.front k).Good :=
  ⟨fun u v h => g.unique (Nat.le_trans u l) (Nat.le_trans v l) h,
   fun u v h => g.seam (Nat.le_trans u l) (Nat.le_trans v l) h,
   fun u v e h => g.along (Nat.lt_of_lt_of_le u l) (Nat.lt_of_lt_of_le v l) e h,
   fun u => g.flip (Nat.lt_of_lt_of_le u l)⟩

theorem Good.retreat (g : r.Good) (l : k ≤ r.len) : (r.retreat k).Good := by
  constructor
  · intro i j a b u v e
    change i ≤ r.len-k at u
    change j ≤ r.len-k at v
    obtain ⟨x,y⟩ := g.unique (Nat.sub_le _ _) (Nat.sub_le _ _) e
    exact ⟨by omega,y⟩
  · intro i j u v e
    change i ≤ r.len-k at u
    change j ≤ r.len-k at v
    apply g.seam (Nat.sub_le _ _) (Nat.sub_le _ _)
    omega
  · intro i j a b u v w e
    change i < r.len-k at u
    change j < r.len-k at v
    have h := g.along (i:=r.len-(i+1)) (j:=r.len-(j+1)) (a:=a) (b:=b)
      (by omega) (by omega) (by omega) (by rcases e with e|e; exact .inl (by omega); exact .inr e)
    rw [show r.len-(i+1)+1=r.len-i by omega,show r.len-(j+1)+1=r.len-j by omega] at h
    simp only [Road.retreat,Apart,inside] at h ⊢
    omega
  intro i u
  change i < r.len-k at u
  have h := g.flip (i:=r.len-(i+1)) (by omega)
  rw [show r.len-(i+1)+1=r.len-i by omega] at h
  change r.side (r.len-(i+1)) = !r.side (r.len-i)
  rw [h,Bool.not_not]

theorem front_letters (r : Road) (i k n : Nat) : (r.front k).letters i n = r.letters i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [letters,letters,ih]; rfl

theorem Good.back (g : r.Good) (l : i+n ≤ r.len) (k : Nat) :
    (r.retreat k).letters i n = (r.letters (r.len-(i+n)) n).reverse := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have x : r.len-(i+(n+1))+n=r.len-(i+1) := by omega
    rw [letters,ih (by omega),letters_split r _ n 1,List.reverse_append,x,
      show i+1+n=i+(n+1) by omega]
    have h := g.backwards (i:=r.len-(i+1)) (by omega)
    rw [show r.len-(i+1)+1=r.len-i by omega] at h
    change r.read (r.len-i) (r.len-(i+1)) :: _ = _
    simp [letters,h,show r.len-(i+1)+1=r.len-i by omega]

theorem Good.split (g : r.Good) (l : k ≤ r.len) :
    r.word = (r.front k).word ++ (r.retreat k).word.reverse := by
  unfold word
  rw [front_letters, g.back (by change 0+(r.len-k) ≤ r.len; omega),List.reverse_reverse]
  simp only [Road.front,Road.retreat,Nat.zero_add,Nat.sub_sub_self l]
  simpa only [Nat.zero_add,Nat.add_sub_of_le l] using letters_split r 0 k (r.len-k)

end Road
end Morgan.Bank
