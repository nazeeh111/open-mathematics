import RoadAngles

/-! On any visible interval the interior leaves all have the same
sign. The two possible grades correspond to its two orientations. -/
namespace Morgan.Bank.Road
open Sweep Comb Arches DiskWords

variable {r : Road} {i j k : Nat}

theorem Good.interior_leaf (g : r.Good) (v : r.Visible) (l : 1 < r.len) :
    ∃ k, 0 < k ∧ k < r.len ∧ r.leaf k := by
  obtain ⟨i,h,a⟩ := minimum (fun t => r.hi (t+1) - r.lo (t+1))
    (show 0 < r.len-1 by omega)
  refine ⟨i+1,by omega,by omega,?_⟩
  intro j b c
  by_cases z : j = 0
  · subst j; exact v.left _ (by omega) (by omega) c
  by_cases e : j = r.len
  · subst j; exact v.right _ (by omega) (by omega) c
  have w := g.order b
  have f := a (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at f
  unfold contains at c
  omega

theorem Good.classify (g : r.Good) (v : r.Visible) (l : 0 < r.len) :
    r.grade = 0 ∨ r.grade = 2 := by
  by_cases m : 1 < r.len
  · obtain ⟨k,a,b,c⟩ := g.interior_leaf v m
    rw [g.grade_leaf v a b c,base]
    split <;> decide
  have e : r.len=1 := by omega
  simp only [grade,base,word,e,letters,turn,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Int.add_zero,read]
  generalize (decide (r.wall 0 false < r.wall 1 false) == !r.face 0) = s
  cases r.dir 0 <;> cases r.dir 1 <;> cases s <;> decide

theorem Good.polarity (g : r.Good) (v : r.Visible) (l : 0 < k) (m : k < r.len)
    (e : r.leaf k) (h : r.grade = 0) : r.dir k = true := by
  have a := g.grade_leaf v l m e
  rw [h,base] at a
  cases u : r.dir k
  · rw [u] at a; contradiction
  rfl

theorem Good.fork (g : r.Good) (v : r.Visible) (l : 0 < k) (m : k < r.len)
    (a : r.maximal k) (h : r.grade = 2*r.base k) :
    (r.front k).grade = r.grade ∧ (r.retreat k).grade = r.grade := by
  obtain ⟨u,w⟩ := v.both l m a
  have x := (g.front (Nat.le_of_lt m)).classify u l
  have y := (g.retreat (Nat.le_of_lt m)).classify w (by change 0 < r.len-k; omega)
  have d := g.split_grade (Nat.le_of_lt m)
  rw [← h] at d
  unfold base at h
  split at h <;> constructor <;> omega

def pad (r : Road) (i : Nat) : Word := if r.dir i then [] else [2]
def openWord (r : Road) := (r.pad 0 ++ r.word) ++ r.pad r.len

theorem pad_rev (r : Road) (i : Nat) : (r.pad i).reverse = r.pad i := by
  unfold pad
  split <;> rfl

theorem Good.fork_word (g : r.Good) (m : k ≤ r.len) (p : r.dir k=true) :
    r.openWord = (r.front k).openWord ++ (r.retreat k).openWord.reverse := by
  have h : (r.front k).pad (r.front k).len = [] := if_pos p
  have a : (r.retreat k).pad (r.retreat k).len = [] :=
    if_pos (by change r.dir (r.len-(r.len-k))=true; rwa [Nat.sub_sub_self m])
  have w : (r.retreat k).pad 0 = r.pad r.len := by
    change r.pad (r.len-0) = _
    rw [Nat.sub_zero]
  have f : (r.front k).pad 0 = r.pad 0 := rfl
  simp only [openWord,h,a,w,f,List.append_nil,List.reverse_append,pad_rev,g.split m,
    List.append_assoc]

end Morgan.Bank.Road
