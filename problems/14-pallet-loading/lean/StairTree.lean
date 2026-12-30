import FifteenRealCuts
import StairScale

/-! A slicing tree with independently specified side lengths for its
two labels. The maximum over fitting sums is superadditive, so it
preserves the joins of a slicing tree after adding empty strips. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Finset Fifteen

inductive Tree (a b c d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | empty (W H : ℕ) : Tree a b c d W H 0 0
  | hor : Tree a b c d a b 1 0
  | ver : Tree a b c d c d 0 1
  | beside {W H U k l K L} :
      Tree a b c d W H k l → Tree a b c d U H K L → Tree a b c d (W+U) H (k+K) (l+L)
  | above {W H V k l K L} :
      Tree a b c d W H k l → Tree a b c d W V K L → Tree a b c d W (H+V) (k+K) (l+L)

variable {a b c d r s u v W H U V k l g : ℕ}

theorem Tree.pad (p : Tree a b c d W H k l) (w : W≤U) (h : H≤V) :
    Tree a b c d U V k l := by
  have f := (p.beside (.empty (U-W) H)).above (.empty (W+(U-W)) (V-H))
  simpa only [Nat.add_sub_of_le w,Nat.add_sub_of_le h,add_zero] using f

theorem Tree.across (p : Tree a b c d W H k l) (n : ℕ) :
    Tree a b c d (n*W) H (n*k) (n*l) := by
  induction n with
  | zero => simpa using Tree.empty (a:=a) (b:=b) (c:=c) (d:=d) 0 H
  | succ n ih => simpa only [Nat.succ_mul] using ih.beside p

theorem Tree.up (p : Tree a b c d W H k l) (n : ℕ) :
    Tree a b c d W (n*H) (n*k) (n*l) := by
  induction n with
  | zero => simpa using Tree.empty (a:=a) (b:=b) (c:=c) (d:=d) W 0
  | succ n ih => simpa only [Nat.succ_mul] using ih.above p

theorem tree_iff : Tree b a a b W H k l ↔ Guillotine W H a b k l := by
  rw [guillotine_iff]
  constructor
  · intro p
    induction p with
    | empty _ _ => exact .empty _ _
    | hor => exact .hor
    | ver => exact .ver
    | beside _ _ x y => exact x.beside y
    | above _ _ x y => exact x.above y
  · intro p
    induction p with
    | empty _ _ => exact .empty _ _
    | hor => exact .hor
    | ver => exact .ver
    | beside _ _ x y => exact x.beside y
    | above _ _ x y => exact x.above y

private theorem super (ha : 0<a) (hb : 0<b) (x y : ℕ) :
    liftAt a b c d x+liftAt a b c d y≤liftAt a b c d (x+y) := by
  let S := (range (y+1) ×ˢ range (y+1)).filter (fun z => z.1*a+z.2*b≤y)
  have ne : S.Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨⟨i,j⟩,mem,eq⟩ := exists_mem_eq_sup S ne (fun z => z.1*c+z.2*d)
  have hit : liftAt a b c d y=i*c+j*d := eq
  have fit : i*a+j*b≤y := (mem_filter.mp mem).2
  rw [hit]
  exact extend ha hb (Nat.add_le_add_left fit x)

private theorem first (ha : 0<a) (hb : 0<b) : c≤liftAt a b c d a := by
  simpa using members (c:=c) (d:=d) (x:=a) (i:=1) (j:=0) ha hb (by simp)

private theorem second (ha : 0<a) (hb : 0<b) : d≤liftAt a b c d b := by
  simpa using members (c:=c) (d:=d) (x:=b) (i:=0) (j:=1) ha hb (by simp)

private theorem Tree.lift (p : Tree a b c d W H k l) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) :
    Tree r s u v (liftAt a c r u W) (liftAt b d s v H) k l := by
  induction p with
  | empty _ _ => exact .empty _ _
  | hor => exact Tree.hor.pad (first ha hc) (first hb hd)
  | ver => exact Tree.ver.pad (second ha hc) (second hb hd)
  | beside _ _ x y => exact (x.beside y).pad (super ha hc _ _) le_rfl
  | above _ _ x y => exact (x.above y).pad le_rfl (super hb hd _ _)

theorem Tree.transfer (p : Tree a b c d W H k l) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (x : FitsInto W a c U r u) (y : FitsInto H b d V s v) :
    Tree r s u v U V k l :=
  (p.lift ha hb hc hd).pad (within x le_rfl) (within y le_rfl)

private theorem reverse {x y : ℕ} (h : FitsInto W a b H x y) :
    FitsInto W b a H y x := by
  intro i j fit
  rw [add_comm]
  exact h j i (by rwa [add_comm])

theorem Scale.cuts (a : Scale d g) :
    Guillotine (width d g) (board d g) (short d g) (long d g) k l ↔
    Tree d d (d-1) (d+1) (columns d g) (height d) k l := by
  rw [← tree_iff]
  have ha := Scale.ha d g
  have hb := Scale.hb d g
  have hp : 0<d-1 := by have := a.large; omega
  exact ⟨fun p => p.transfer hb ha ha hb a.left (reverse a.right),
    fun p => p.transfer a.hd a.hd hp (Nat.succ_pos _) a.left_back (reverse a.right_back)⟩

#print axioms tree_iff
#print axioms Tree.transfer
#print axioms Scale.cuts
end PalletLoading.Support.Sampling.Profile.Stairs
