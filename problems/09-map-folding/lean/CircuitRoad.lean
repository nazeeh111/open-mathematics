import TransitBalance

/-! Alternating two-page circuits. The final column repeats the
first. Cutting off that duplicate gives an ordinary open path. -/
namespace Morgan.Bank.Road
open Comb Arches DiskWords Sweep

structure Circuit (r : Road) : Prop where
  pos : 0 < r.len
  even : r.len%2=0
  lastWall : r.wall r.len = r.wall 0
  lastDir : r.dir r.len = r.dir 0
  unique : ∀ {i j a b}, i < r.len → j < r.len → r.wall i a = r.wall j b → i=j ∧ a=b
  seam : ∀ {i j}, i < r.len → j < r.len → i ≠ j →
    Apart (r.wall i false) (r.wall i true) (r.wall j false) (r.wall j true)
  along : ∀ {i j a b}, i < r.len → j < r.len → i%2 = j%2 → (i ≠ j ∨ a ≠ b) →
    Apart (r.wall i a) (r.wall (i+1) a) (r.wall j b) (r.wall (j+1) b)
  flip : ∀ {i}, i < r.len → r.side (i+1) = !r.side i

def shift (r : Road) (k i : Nat) := if k+i < r.len then k+i else k+i-r.len
def roll (r : Road) (k : Nat) : Road :=
  ⟨r.len,fun j => r.wall (r.shift k j),fun j => r.dir (r.shift k j)⟩

variable {r : Road} {i j n k : Nat} {a b : Bool}

theorem Circuit.cut (c : r.Circuit) (l : k < r.len) : (r.front k).Good :=
  ⟨fun u w e => c.unique (Nat.lt_of_le_of_lt u l) (Nat.lt_of_le_of_lt w l) e,
    fun u w e => c.seam (Nat.lt_of_le_of_lt u l) (Nat.lt_of_le_of_lt w l) e,
    fun u w e f => c.along (Nat.lt_trans u l) (Nat.lt_trans w l) e f,
    fun u => c.flip (Nat.lt_trans u l)⟩

theorem shift_bound (l : k < r.len) (u : i ≤ r.len) : r.shift k i < r.len := by
  unfold shift
  split <;> omega

theorem shift_inj (_l : k < r.len) (u : i < r.len) (v : j < r.len)
    (e : r.shift k i = r.shift k j) : i=j := by
  unfold shift at e
  split at e <;> split at e <;> omega

theorem Circuit.after_wall (c : r.Circuit) (_l : k < r.len) (_u : i < r.len) :
    r.wall (r.shift k (i+1)) = r.wall (r.shift k i + 1) := by
  by_cases e : k+i+1=r.len
  · rw [shift,shift,if_neg (by omega),if_pos (by omega),← Nat.add_assoc,e,
      Nat.sub_self,c.lastWall]
  apply congrArg r.wall
  unfold shift
  split <;> split <;> omega

theorem Circuit.after_dir (c : r.Circuit) (_l : k < r.len) (_u : i < r.len) :
    r.dir (r.shift k (i+1)) = r.dir (r.shift k i + 1) := by
  by_cases e : k+i+1=r.len
  · rw [shift,shift,if_neg (by omega),if_pos (by omega),← Nat.add_assoc,e,
      Nat.sub_self,c.lastDir]
  apply congrArg r.dir
  unfold shift
  split <;> split <;> omega

theorem Circuit.rotate (c : r.Circuit) (l : k < r.len) : (r.roll k).Circuit := by
  have e : r.shift k r.len = r.shift k 0 := by
    unfold shift
    split <;> split <;> omega
  refine ⟨c.pos,c.even,congrArg r.wall e,congrArg r.dir e,?_,?_,?_,?_⟩
  · intro i j a b u w h
    obtain ⟨z,f⟩ := c.unique (a:=a) (b:=b)
      (shift_bound l (i:=i) (Nat.le_of_lt u)) (shift_bound l (i:=j) (Nat.le_of_lt w)) h
    exact ⟨shift_inj l u w z,f⟩
  · intro i j u w n
    exact c.seam (shift_bound l (i:=i) (Nat.le_of_lt u))
      (shift_bound l (i:=j) (Nat.le_of_lt w)) (fun z => n (shift_inj l u w z))
  · intro i j a b u w p d
    simp only [roll,c.after_wall l (show i < r.len from u),
      c.after_wall l (show j < r.len from w)]
    apply c.along (shift_bound l (Nat.le_of_lt u)) (shift_bound l (Nat.le_of_lt w))
    · have := c.even
      unfold shift
      split <;> split <;> omega
    exact d.imp_left (fun h f => h (shift_inj l u w f))
  intro i u
  have m : i < r.len := u
  change (r.dir (r.shift k (i+1)) == decide (r.wall (r.shift k (i+1)) true <
      r.wall (r.shift k (i+1)) false)) = !r.side (r.shift k i)
  rw [c.after_wall l m,c.after_dir l m]
  exact c.flip (shift_bound l (Nat.le_of_lt m))

end Morgan.Bank.Road
