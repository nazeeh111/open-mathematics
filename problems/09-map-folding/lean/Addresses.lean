import ColumnLengths

/-! The bijection between row-column cells and the pass coordinates. -/
namespace ThreeRows.Columns
open Lift Transmission

variable {f : Program} {i s k r c u v : Nat}

def rev (i n c : Nat) := if i%2 = 0 then c else n - 1 - c

theorem rev_lt (i : Nat) (h : c < u) : rev i u c < u := by
  unfold rev; split <;> omega

theorem twice (i : Nat) (h : c < u) : rev i u (rev i u c) = c := by
  unfold rev; split <;> omega

def full (f : Program) (i s c : Nat) :=
  before f i + rev i (length f i) (start f i s + c)

def localCell (f : Program) (r k : Nat) : Cell :=
  let (i,t) := locate (length f) f.p k
  let (s,c) := locate (widths f i) (finish f+1) (rev i (length f i) t)
  ⟨s,i,r * widthAt f s i + c⟩

def site (f : Program) (i s r c : Nat) : Cell := ⟨s,i,r * widthAt f s i + c⟩
def row (f : Program) (x : Cell) := x.a / widthAt f x.s x.i
def col (f : Program) (x : Cell) := full f x.i x.s (x.a % widthAt f x.s x.i)

theorem inside (hs : s ≤ finish f) (hc : c < widthAt f s i) :
    start f i s + c < length f i :=
  in_range (w := widths f i) (Nat.lt_succ_of_le hs) hc

theorem full_lt (hi : i < f.p) (hs : s ≤ finish f) (hc : c < widthAt f s i) :
    full f i s c < columns f :=
  in_range (w := length f) hi (rev_lt i (inside hs hc))

theorem local_full (hi : i < f.p) (hs : s ≤ finish f) (hc : c < widthAt f s i) (r : Nat) :
    localCell f r (full f i s c) = site f i s r c := by
  have h := inside hs hc
  have a := locate_sums (length f) hi (rev_lt i h)
  have b := locate_sums (widths f i) (Nat.lt_succ_of_le hs) (c := c) hc
  change locate (length f) f.p (full f i s c) = _ at a
  change locate (widths f i) (finish f+1) (start f i s + c) = _ at b
  simp only [localCell,a,twice i h,b]
  rfl

theorem any_column (hk : k < columns f) :
    ∃ i s c, i < f.p ∧ s ≤ finish f ∧ c < widthAt f s i ∧ k = full f i s c := by
  have h := found (w := length f) (n := f.p) hk
  generalize locate (length f) f.p k = u at h
  obtain ⟨i,t⟩ := u
  change i < f.p ∧ t < length f i ∧ before f i + t = k at h
  have h' := found (w := widths f i) (n := finish f+1) (k := rev i (length f i) t) (rev_lt i h.2.1)
  generalize locate (widths f i) (finish f+1) (rev i (length f i) t) = v at h'
  obtain ⟨s,c⟩ := v
  change s < finish f+1 ∧ c < widthAt f s i ∧ start f i s + c = rev i (length f i) t at h'
  refine ⟨i,s,c,h.1,Nat.le_of_lt_succ h'.1,h'.2.1,?_⟩
  rw [full,h'.2.2,twice _ h.2.1,h.2.2]

theorem row_site (hc : c < widthAt f s i) (r : Nat) : row f (site f i s r c) = r := by
  have p := width_pos f s i
  change (r * widthAt f s i + c) / widthAt f s i = r
  rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hc,Nat.zero_add]

theorem col_site (hc : c < widthAt f s i) (r : Nat) :
    col f (site f i s r c) = full f i s c := by
  change full f i s ((r*widthAt f s i+c) % widthAt f s i) = full f i s c
  rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]

theorem is_site (hi : i < f.p) (hs : s ≤ finish f)
    (hr : r < 3) (hc : c < widthAt f s i) : IsCell f (site f i s r c) := by
  refine ⟨hs,hi,?_⟩
  change r * widthAt f s i + c < 3 * widthAt f s i
  rw [← Nat.div_lt_iff_lt_mul (width_pos f s i)]
  change row f (site f i s r c) < 3
  rw [row_site hc]
  exact hr

theorem is_local (hr : r < 3) (hk : k < columns f) : IsCell f (localCell f r k) := by
  obtain ⟨i,s,c,hi,hs,hc,rfl⟩ := any_column hk
  rw [local_full hi hs hc]
  exact is_site hi hs hr hc

theorem global_local (r : Nat) (hk : k < columns f) :
    row f (localCell f r k) = r ∧ col f (localCell f r k) = k := by
  obtain ⟨i,s,c,hi,hs,hc,rfl⟩ := any_column hk
  rw [local_full hi hs hc]
  exact ⟨row_site hc r,col_site hc r⟩

theorem local_global {x : Cell} (hx : IsCell f x) :
    row f x < 3 ∧ col f x < columns f ∧ localCell f (row f x) (col f x) = x := by
  rcases x with ⟨s,i,a⟩
  change s ≤ finish f ∧ i < f.p ∧ a < 3 * widthAt f s i at hx
  have pos := width_pos f s i
  have m := Nat.mod_lt a pos
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr hx.2.2,full_lt hx.2.1 hx.1 m,?_⟩
  unfold col row
  dsimp only
  rw [local_full hx.2.1 hx.1 m,site,Nat.mul_comm,Nat.div_add_mod]

theorem opposite (hs : s ≤ finish f)
    (hd : c + 1 < widthAt f s i) :
    let a := full f i s c
    let b := full f i s (c+1)
    let page := (parity (style f s) + c) % 2
    (a+1 = b ∧ a%2 = page) ∨ (b+1 = a ∧ b%2 = page) := by
  have a := even_before f i
  have b := even_length f i
  have h := alignment f i hs
  have h' := inside hs hd
  dsimp only [full,rev]
  split <;> omega

end ThreeRows.Columns
