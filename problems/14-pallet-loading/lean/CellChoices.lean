import CellCounterparts

/-!
A side supplies either a fixed corner, or the depth of one selected
contact. The presence of a selected contact is fixed by the endpoints
of the tape. If two interleavings select the same kind, then their
selected contacts have the same depth.
-/
namespace PalletLoading.Cells.Section

variable {a b H W y z : ℕ} {e f : Tape} {u v w : Contact}

def selectedKind (a b y : ℕ) (e : Tape) : Option Bool :=
  (live a b y e.contacts).head?.map (fun c => c.face.kind)

theorem equal_live_length (l : Proper a b H W e) (r : Proper a b H W f)
    (same : SameTape e f) (cop : a.Coprime b) (sm : y < a*b) :
    (live a b y e.contacts).length = (live a b y f.contacts).length := by
  cases hw : e.wall with
  | false =>
    have eq := live_count cop sm (l.fills hw)
    have eq' := live_count cop sm (r.fills (same.wall.symm.trans hw))
    rw [same.low,same.high] at eq
    exact Int.ofNat_inj.mp (eq.trans eq'.symm)
  | true =>
    rw [(l.empty hw).2.2,(r.empty (same.wall.symm.trans hw)).2.2]

theorem unique_live (l : Proper a b H W e) (cop : a.Coprime b) (sm : y < a*b) :
    (live a b y e.contacts).length ≤ 1 := by
  cases hw : e.wall with
  | false =>
    have eq := live_count cop sm (l.fills hw)
    have low := reach_bit a b y e.low.extent
    have high := reach_bit a b y (H-e.high.extent)
    omega
  | true => rw [(l.empty hw).2.2]; simp [live]

theorem singleton_live (l : Proper a b H W e) (cop : a.Coprime b) (sm : y < a*b)
    (mem : u ∈ live a b y e.contacts) :
    live a b y e.contacts = [u] := by
  have bound := unique_live l cop sm
  obtain ⟨i,j,e⟩ := List.mem_iff_append.mp mem
  rw [e,List.length_append,List.length_cons] at bound
  rw [e,List.eq_nil_of_length_eq_zero (show i.length = 0 by omega),
    List.eq_nil_of_length_eq_zero (show j.length = 0 by omega)]
  rfl

theorem contact_injective (l : Proper a b H W e) (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (small : H < a*b)
    (hu : u ∈ e.contacts) (hv : v ∈ e.contacts)
    (kind : u.face.kind = v.face.kind)
    (res : u.face.start % other a b u.face.kind = v.face.start % other a b v.face.kind) :
    u = v := by
  have active : e.wall = false := by
    cases h : e.wall
    · rfl
    · rw [(l.empty h).2.2] at hu
      simp at hu
  have p : u.face ∈ e.contacts.map Contact.face := List.mem_map.mpr ⟨u,hu,rfl⟩
  have q : v.face ∈ e.contacts.map Contact.face := List.mem_map.mpr ⟨v,hv,rfl⟩
  have matchU : u.face.matches a b u.face.start := rfl
  have matchV : v.face.matches a b u.face.start := by
    unfold Piece.matches
    rw [←res,←kind]
  have eq := (l.fills active).unique cop ((Nat.sub_le _ _).trans_lt small)
    p q kind matchU matchV
  have hs : u.face.start < a*b :=
    lt_trans (Nat.lt_add_of_pos_right (width_pos pa pb u.face.kind))
      (lt_of_le_of_lt (l.fit hu) small)
  have here : u ∈ live a b u.face.start e.contacts := by
    apply List.mem_filter.mpr
    refine ⟨hu,beq_iff_eq.mpr ?_⟩
    exact if_pos ⟨le_rfl,rfl⟩
  have there : v ∈ live a b u.face.start e.contacts := by
    apply List.mem_filter.mpr
    refine ⟨hv,beq_iff_eq.mpr ?_⟩
    rw [eq]
    exact if_pos ⟨le_rfl,rfl⟩
  have same := singleton_live l cop hs here
  rw [same] at there
  exact (List.mem_singleton.mp there).symm

theorem match_selected (l : Proper a b H W e) (r : Proper a b H W f)
    (same : SameTape e f) (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (small : H < a*b) (hu : u ∈ live a b y e.contacts)
    (hv : v ∈ live a b y f.contacts) (kind : u.face.kind = v.face.kind) :
    u.depth = v.depth := by
  obtain ⟨uIn,liveU⟩ := List.mem_filter.mp hu
  obtain ⟨vIn,liveV⟩ := List.mem_filter.mp hv
  obtain ⟨w,wm,matchData⟩ := same_place l r same uIn
  have key (t : Contact) (active : (aligned a b y t.face == 1) = true) :
      t.face.start % other a b t.face.kind = y % other a b t.face.kind := by
    have h := beq_iff_eq.mp active
    unfold aligned hit at h
    split at h
    · rename_i cond
      exact cond.2
    · contradiction
  have res := matchData.residue.symm.trans (key u liveU)
  rw [kind,←key v liveV] at res
  have eq := contact_injective r pa pb cop small wm vIn (matchData.kind.symm.trans kind) res
  rw [←eq]
  exact matchData.depth

theorem end_by_kind (l : Proper a b H W e) (r : Proper a b H W f)
    (same : SameTape e f) (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (small : H < a*b) (inside : y < H) (kind : selectedKind a b y e = selectedKind a b y f) :
    border a b y e = border a b y f := by
  have eq := equal_live_length l r same cop (inside.trans small)
  unfold border
  rw [same.wall,same.low,same.high]
  unfold selectedKind at kind
  cases uList : live a b y e.contacts with
  | nil =>
    rw [uList,List.length_nil] at eq
    rw [List.eq_nil_of_length_eq_zero eq.symm]
  | cons u a1 =>
    cases vList : live a b y f.contacts with
    | nil =>
      rw [uList,vList,List.length_nil,List.length_cons] at eq
      omega
    | cons v a2 =>
      have hu : u ∈ live a b y e.contacts := by rw [uList]; exact List.mem_cons_self
      have hv : v ∈ live a b y f.contacts := by rw [vList]; exact List.mem_cons_self
      rw [uList,vList] at kind
      have k : u.face.kind = v.face.kind := by simpa using kind
      simp only [match_selected l r same pa pb cop small hu hv k]

end PalletLoading.Cells.Section
