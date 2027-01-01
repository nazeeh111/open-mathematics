import CellChoices
import CellLocal

/-!
A single comparison (or a constant) on each of the two opposed
sides determines a start threshold. The indices of both comparisons
can be chosen from the dimensions, side data and probe alone.
-/
namespace PalletLoading.Cells.Section
variable {a b W H y p i j : ℕ} {e f g : Tape} {F G J : Frame}

/-- After i previous width-b contacts, the next one wins exactly
when it has at most j width-a predecessors. The comparison is
constant if one of the two positions is absent. -/
def earlier (e : Tape) (i j : ℕ) : Prop :=
  ∃ u k, Placed e u i k ∧ u.face.kind = false ∧ k ≤ j

theorem selected_iff (h : Proper a b H W e) (cop : a.Coprime b) (sm : y < a*b)
    (k : Bool) :
    selectedKind a b y e = some k ↔ ∃ u ∈ live a b y e.contacts, u.face.kind = k := by
  constructor
  · intro flag
    unfold selectedKind at flag
    cases l : live a b y e.contacts with
    | nil => simp [l] at flag
    | cons u s =>
      have key : u.face.kind = k := by simpa [l] using flag
      exact ⟨u,List.mem_cons_self,key⟩
  · rintro ⟨u,hu,hk⟩
    unfold selectedKind
    rw [singleton_live h cop sm hu]
    simp [hk]

theorem earlier_iff (h : Proper a b H W e) (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (sm : y < a*b)
    (atY : y = e.low.extent + b*i + a*j) :
    earlier e i j ↔ selectedKind a b y e = some false := by
  rw [selected_iff h cop sm]
  constructor
  · rintro ⟨u,k,pos,kind,le⟩
    have atLoc : y = e.low.extent + width a b u.face.kind*i + other a b u.face.kind*j := by
      rw [kind]
      exact atY
    have on := (pos.chosen pa pb h atLoc).mpr le
    exact ⟨u,List.mem_filter.mpr ⟨pos.mem,beq_iff_eq.mpr on⟩,kind⟩
  · rintro ⟨u,hu,kind⟩
    obtain ⟨mem,on⟩ := List.mem_filter.mp hu
    obtain ⟨l,k,pos⟩ := exists_position mem
    have atLoc : y = e.low.extent + width a b u.face.kind*i + other a b u.face.kind*j := by
      rw [kind]
      exact atY
    obtain ⟨eq,le⟩ := pos.only cop sm h atLoc (beq_iff_eq.mp on)
    subst l
    exact ⟨u,k,pos,kind,le⟩

theorem no_choice (h : Proper a b H W e)
    (none : ¬∃ i j : ℕ, y = e.low.extent + b*i + a*j) :
    live a b y e.contacts = [] := by
  cases l : live a b y e.contacts with
  | nil => rfl
  | cons u s =>
    have mem : u ∈ live a b y e.contacts := by rw [l]; exact List.mem_cons_self
    obtain ⟨inSide,on⟩ := List.mem_filter.mp mem
    obtain ⟨i,j,pos⟩ := exists_position inSide
    have loc := pos.origin h
    have active := beq_iff_eq.mp on
    unfold aligned hit at active
    split at active
    · rename_i condition
      obtain ⟨d,hd⟩ := (hits_iff _ _ _).mp condition
      rw [loc] at hd
      exfalso
      apply none
      cases kind : u.face.kind with
      | false =>
        simp [width,other,kind] at hd
        exact ⟨i,j+d,by rw [Nat.mul_add]; omega⟩
      | true =>
        simp [width,other,kind] at hd
        exact ⟨j+d,i,by rw [Nat.mul_add]; omega⟩
    · contradiction

theorem selected_equal (l : Proper a b H W e) (r : Proper a b H W f)
    (same : SameTape e f) (cop : a.Coprime b) (sm : y < a*b)
    (flag : selectedKind a b y e = some false ↔ selectedKind a b y f = some false) :
    selectedKind a b y e = selectedKind a b y f := by
  have count := equal_live_length l r same cop sm
  unfold selectedKind at flag ⊢
  cases first : live a b y e.contacts with
  | nil =>
    rw [first,List.length_nil] at count
    rw [List.eq_nil_of_length_eq_zero count.symm]
  | cons u s =>
    cases last : live a b y f.contacts with
    | nil =>
      rw [first,last,List.length_nil,List.length_cons] at count
      omega
    | cons v t =>
      rw [first,last] at flag
      cases hu : u.face.kind <;> cases hv : v.face.kind <;> simp [hu,hv] at flag ⊢

theorem SameTape.trans (h : SameTape e f) (k : SameTape f g) : SameTape e g :=
  ⟨h.low.trans k.low,h.high.trans k.high,h.wall.trans k.wall,
    fun t => (h.lists t).trans (k.lists t)⟩

theorem SameBoundary.trans (h : SameBoundary F G) (k : SameBoundary G J) : SameBoundary F J :=
  ⟨h.west.trans k.west,h.east.trans k.east,h.south.trans k.south,h.north.trans k.north⟩

theorem SameBoundary.transpose (h : SameBoundary F G) :
    SameBoundary (transposeFrame F) (transposeFrame G) :=
  ⟨h.south,h.north,h.west,h.east⟩

def Query (a b y p i j : ℕ) : Prop :=
  (∃ r s, y = p + b*r + a*s) → y = p + b*i + a*j

theorem query_exists (a b y p : ℕ) : ∃ i j, Query a b y p i j := by
  by_cases h : ∃ r s, y = p + b*r + a*s
  · obtain ⟨i,j,e⟩ := h
    exact ⟨i,j,fun _ => e⟩
  · exact ⟨0,0,fun k => False.elim (h k)⟩

theorem Query.agree (key : Query a b y p i j) (left : e.low.extent = p)
    (l : Proper a b H W e) (r : Proper a b H W f) (same : SameTape e f)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (size : H < a*b) (inside : y < H)
    (equiv : earlier e i j ↔ earlier f i j) : border a b y e = border a b y f := by
  have sm := inside.trans size
  apply end_by_kind l r same pa pb cop size inside
  by_cases indices : ∃ l k, y = p + b*l + a*k
  · have first : y = e.low.extent + b*i + a*j := by rw [left]; exact key indices
    have last : y = f.low.extent + b*i + a*j := by rw [←same.low]; exact first
    rw [earlier_iff l pa pb cop sm first, earlier_iff r pa pb cop sm last] at equiv
    exact selected_equal l r same cop sm equiv
  · have noE : ¬∃ k m, y = e.low.extent + b*k + a*m := by rw [left]; exact indices
    have noF : ¬∃ k m, y = f.low.extent + b*k + a*m := by rw [←same.low]; exact noE
    rw [selectedKind,selectedKind,no_choice l noE,no_choice r noF]

/-- F supplies just the template. It need not be a valid filling.
The same two keys work for any two feasible orders G and J. -/
theorem all_orders (F : Frame) (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (sw : W < a*b) (sh : H < a*b) (inside : y < H) :
    ∃ i j k l, ∀ G J, Tiling a b W H G → Tiling a b W H J →
      SameBoundary F G → SameBoundary F J →
      (earlier G.west i j ↔ earlier J.west i j) →
      (earlier G.east k l ↔ earlier J.east k l) →
      ∀ z ∈ G.inside, ∀ u ∈ J.inside, slotKey a b z = slotKey a b u →
      z.originY % width a b z.kind = y % width a b z.kind →
      (z.originY ≤ y ↔ u.originY ≤ y) := by
  obtain ⟨i,j,left⟩ := query_exists a b y F.west.low.extent
  obtain ⟨k,l,right⟩ := query_exists a b y F.east.low.extent
  refine ⟨i,j,k,l,?_⟩
  intro G J h g f t low high z hz u hu key res
  have same := f.symm.trans t
  have first := left.agree (congrArg Corner.extent f.west.low.symm)
    h.west g.west same.west pa pb cop sh inside low
  have last := right.agree (congrArg Corner.extent f.east.low.symm)
    h.east g.east same.east pa pb cop sh inside high
  exact threshold_local pa pb cop sw sh h g same ⟨first,last⟩ inside hz hu key res

end PalletLoading.Cells.Section
