import ReadSplit
import StripSlots

namespace Morgan.Packed
open Comb

structure Data where
  v : Strip
  corner : Nat → Nat
  right : Nat → Nat
  valid : Nat → Nat
  length : Nat
  dir_eq : ∀ r, r < v.period → right r = (direction v r).toNat
  glyph_eq : ∀ r, r < v.period → corner r = token v r

def Data.req (x : Data) (p a : Nat) :=
  query x.v.n x.length p a x.corner x.right x.valid

def Data.dir (x : Data) (k i : Nat) :=
  br (less i 2) (1-i) (x.right ((k+i-2)%(2*x.v.n)))

def Data.atom (x : Data) (k i : Nat) :=
  br (less i 2) 2 (x.corner ((k+i-1)%(2*x.v.n)))

def UpTo (n : Nat) (C : Nat → Prop) (i : Nat) := i < last n + 1 → C i

def Abides (x : Data) (p : Nat) :=
  ∀ k i j s, Anchor x.v k → Small x.v.n k i j s → p = addr x.v.n k i j s →
    Sweep.Accept (layout x.v k) i j (decode x.v.n s)

variable {x : Data} {p a k i j s : Nat}

theorem size_eq (v : Strip) (k : Nat) : (layout v k).size = width v.n := by
  rw [whole_size]; unfold width Strip.period; omega

theorem local_dir (x : Data) (h : Anchor x.v k) {i} (bound : i ≤ width x.v.n) :
    x.dir k i = ((layout x.v k).pos i).toNat := by
  have n : x.v.period = 2*x.v.n := by unfold Strip.period; omega
  have b : i ≤ x.v.period+1 := by unfold width at bound; omega
  by_cases l : 2 ≤ i
  · have lt := Nat.not_lt_of_ge l
    simp only [Data.dir,less,if_neg lt,br,if_pos,← n,layout]
    rw [← at_mod h.index l b,x.dir_eq _ (at_bounds h.index l b)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem local_atom (x : Data) (h : Anchor x.v k) {i} (bound : i < width x.v.n) :
    x.atom k i = (layout x.v k).atom i := by
  have n : x.v.period = 2*x.v.n := by unfold Strip.period; omega
  have b : i+1 ≤ x.v.period+1 := by unfold width at bound; omega
  by_cases l : 2 ≤ i
  · have lt := Nat.not_lt_of_ge l
    simp only [Data.atom,less,if_neg lt,br,if_pos,← n,layout]
    rw [show k+i-1 = k+(i+1)-2 by omega,← at_mod h.index (by omega) b,
      x.glyph_eq _ (at_bounds h.index (by omega) b)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem request_port (x : Data) (h : Anchor x.v k) (u : Small x.v.n k i j s) :
    x.req (addr x.v.n k i j s) a =
    table x.v.n k i j s a (x.dir k) (x.atom k) := by
  have lim := u.bounds.1
  have n := h.pos
  obtain ⟨a1,a2,a3,a4⟩ := u.decode
  unfold Data.req query
  dsimp only
  rw [a1,a2,a3,a4]
  simp only [select,same,less,if_neg (show addr x.v.n k i j s ≠ 0 by omega),
    if_neg (show ¬ addr x.v.n k i j s < x.v.n by omega),br,if_pos,Data.atom,Data.dir]
  rfl

theorem abide_step (x : Data) (p a : Nat) (t : a < 7*base x.v.n*base x.v.n)
    (r : Rows (UpTo x.v.n (Abides x)) (x.req p a)) : Abides x p := by
  intro k i j s h u eq
  subst p
  rw [request_port _ h u] at r
  have second : (layout x.v k).atom 1 = 2 := rfl
  have sub : Test (layout x.v k) x.v.n k (x.atom k) (UpTo x.v.n (Abides x)) := by
    refine ⟨turns h,rfl,size_eq _ _,fun _ e => local_atom x h e,?_⟩
    intro i j t hi hj ht ok
    have aux : Small x.v.n k i j t := ⟨u.anc,hi,hj,ht⟩
    exact ok (Nat.lt_succ_of_lt aux.bounds.2) _ _ _ _ h aux rfl
  exact interval second sub u t (fun _ e => local_dir x h e) r

theorem root_query (x : Data) (a : Nat) :
    x.req 0 a = initial x.v.n x.length a x.corner x.right := by
  simp [Data.req,query,select,br,same]

theorem check_query (x : Data) (p a : Nat) (lo : 0 < p) (hi : p < x.v.n) :
    x.req p a = blank (x.valid (p-1)) := by
  simp [Data.req,query,select,br,same,less,Nat.ne_of_gt lo,hi]

theorem initial_ok (x : Data) {C : Nat → Prop}
    (h : Rows (UpTo x.v.n C) (x.req 0 a)) :
    Anchor x.v a ∧ x.length = 3*x.v.n-2 ∧
    (∀ i, i+1 < x.v.n → C (i+1)) ∧ C (addr x.v.n a 0 (width x.v.n) (width x.v.n)) := by
  rw [root_query] at h
  obtain ⟨e,v⟩ := h
  simp only [initial,times,less_iff,same_iff] at e
  obtain ⟨⟨⟨⟨n,len⟩,b⟩,glyph⟩,p⟩ := e
  have bk : a < x.v.period := by unfold Strip.period; omega
  rw [x.glyph_eq _ bk] at glyph
  rw [x.dir_eq _ bk] at p
  have sx : Small x.v.n a 0 (width x.v.n) (width x.v.n) :=
    ⟨b,by omega,Nat.le_refl _,by unfold base; omega⟩
  obtain ⟨l,r⟩ := sx.bounds
  refine ⟨⟨n,bk,glyph,by simpa using p⟩,len,?_,?_⟩
  · intro i ih
    exact v _ (by simp [initial,less,br,ih]) (by omega)
  apply v _ _ (by omega)
  simp [initial,br,less,same,Nat.not_lt.mpr l]

end Morgan.Packed
