import Cuts
import Upper

namespace Tangrams

private def NonemptyPieces {α : Type} (pieces : List (List α)) : Prop :=
  ∀ p ∈ pieces, p ≠ []

def CommonRefinement {α : Type} (left right : List (List α)) : Prop :=
  ∃ leftGroups rightGroups : List (List (List α)),
    leftGroups.map List.flatten = left ∧ rightGroups.map List.flatten = right ∧
    leftGroups.flatten = rightGroups.flatten ∧
    NonemptyPieces leftGroups.flatten ∧
    leftGroups.flatten.length ≤ left.length + right.length - 1

private theorem common_swap {α : Type} {left right : List (List α)}
    (h : CommonRefinement left right) : CommonRefinement right left := by
  obtain ⟨a, b, ha, hb, hab, hn, hk⟩ := h
  exact ⟨b, a, hb, ha, hab.symm, hab ▸ hn, by simpa [← hab, Nat.add_comm] using hk⟩

private theorem add_equal_head {α : Type} {left right : List (List α)}
    {p : List α} (hp : p ≠ []) (h : CommonRefinement left right) :
    CommonRefinement (p :: left) (p :: right) := by
  obtain ⟨a, b, ha, hb, hab, hn, hk⟩ := h
  refine ⟨[p] :: a, [p] :: b, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ha
  · simpa using hb
  · simp [hab]
  · intro piece hpiece
    rcases List.mem_cons.mp (by simpa using hpiece : piece ∈ p :: a.flatten) with h | h
    · simpa [h] using hp
    · exact hn piece h
  · simp only [List.flatten_cons, List.singleton_append, List.length_cons]
    omega

private theorem add_shorter_head {α : Type} {p tail : List α}
    {left right : List (List α)} (hp : p ≠ [])
    (h : CommonRefinement left (tail :: right)) :
    CommonRefinement (p :: left) ((p ++ tail) :: right) := by
  obtain ⟨a, b, ha, hb, hab, hn, hk⟩ := h
  cases b with
  | nil => simp at hb
  | cons group rest =>
    obtain ⟨hgroup, hrest⟩ := List.cons.inj hb
    refine ⟨[p] :: a, (p :: group) :: rest, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using ha
    · simp [hgroup, hrest]
    · simp [hab]
    · intro piece hpiece
      rcases List.mem_cons.mp (by simpa using hpiece : piece ∈ p :: a.flatten) with h | h
      · simpa [h] using hp
      · exact hn piece h
    · simp only [List.flatten_cons, List.singleton_append, List.length_cons] at hk ⊢
      omega

/-- Split the two assemblies at the union of their boundaries. A common
partition has at most one fewer piece than the sum of the two counts. -/
theorem common_refinement {α : Type} (left right : List (List α))
    (hl : NonemptyPieces left) (hr : NonemptyPieces right)
    (eq : left.flatten = right.flatten) : CommonRefinement left right := by
  generalize total : left.length + right.length = n
  induction n using Nat.strongRecOn generalizing left right with
  | ind n ih =>
    have smaller (l r : List (List α)) (h : l.length + r.length < n) :
        NonemptyPieces l → NonemptyPieces r → l.flatten = r.flatten → CommonRefinement l r :=
      fun hl hr eq => ih (l.length + r.length) h l r hl hr eq rfl
    cases left with
    | nil =>
      cases right with
      | nil => exact ⟨[], [], rfl, rfl, rfl, by simp [NonemptyPieces], by simp⟩
      | cons r rs =>
        have hz : (r :: rs).flatten = [] := eq.symm
        exact False.elim (hr r (by simp) ((List.flatten_eq_nil_iff.mp hz) r (by simp)))
    | cons l ls =>
      cases right with
      | nil =>
        have hz : (l :: ls).flatten = [] := eq
        exact False.elim (hl l (by simp) ((List.flatten_eq_nil_iff.mp hz) l (by simp)))
      | cons r rs =>
        have hl0 := hl l (by simp)
        have hr0 := hr r (by simp)
        have hls : NonemptyPieces ls := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have hrs : NonemptyPieces rs := fun x hx => hr x (List.mem_cons_of_mem _ hx)
        change l ++ ls.flatten = r ++ rs.flatten at eq
        rcases List.append_eq_append_iff.mp eq with ⟨tail, htail, eqtail⟩ | ⟨tail, htail, eqtail⟩
        · cases tail with
          | nil =>
            simp at htail eqtail
            subst r
            exact add_equal_head hl0 (smaller ls rs (by simp at total; omega) hls hrs eqtail)
          | cons t ts =>
            subst r
            have newRight : NonemptyPieces ((t :: ts) :: rs) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · simp
              · exact hrs x hx
            exact add_shorter_head hl0 (smaller ls ((t :: ts) :: rs) (by simp at total ⊢; omega) hls newRight eqtail)
        · cases tail with
          | nil =>
            simp at htail eqtail
            subst l
            exact add_equal_head hr0 (smaller ls rs (by simp at total; omega) hls hrs eqtail.symm)
          | cons t ts =>
            subst l
            have newLeft : NonemptyPieces ((t :: ts) :: ls) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · simp
              · exact hls x hx
            exact common_swap
              (add_shorter_head hr0 (smaller rs ((t :: ts) :: ls) (by simp at total ⊢; omega) hrs newLeft eqtail))


private theorem lift_permutation {α β : Type} (f : α → β)
    {labels : List β} {data : List α} (h : labels.Perm (data.map f)) :
    ∃ reordered : List α, reordered.map f = labels ∧ reordered.Perm data := by
  induction labels generalizing data with
  | nil =>
    obtain rfl : data = [] := by
      have hh := h.length_eq
      cases data <;> simp_all
    exact ⟨[], rfl, .refl _⟩
  | cons label labels ih =>
    have present : label ∈ data.map f := h.mem_iff.mp (by simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp present
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hx
    have rotate : List.Perm (before ++ x :: after) (x :: (before ++ after)) :=
      List.perm_middle
    have shorter : List.Perm labels ((before ++ after).map f) := by
      exact List.Perm.cons_inv (h.trans (rotate.map f))
    obtain ⟨other, hother, pother⟩ := ih shorter
    exact ⟨x :: other, by simp [hother], (pother.cons x).trans rotate.symm⟩

/-- Multiset version of paired blocks. Distinct occurrences can carry equal
words, including when separate twin pairs have identical contents. -/
def PairedPieces {α : Type} (w : List α) : Prop :=
  ∃ pieces twins : List (List α),
    pieces.flatten = w ∧ NonemptyPieces pieces ∧
    pieces.Perm (twins ++ twins) ∧ twins.length ≤ 5

theorem cut_yields_paired_pieces {α : Type} {w : List α} (cut : CutWitness w 5) :
    PairedPieces w := by
  obtain ⟨pieces, left, right, whole, nonempty, count, arrange, same, _⟩ := cut
  have hl : NonemptyPieces left := fun p hp =>
    nonempty p (arrange.mem_iff.mpr (List.mem_append_left _ hp))
  have hr : NonemptyPieces right := fun p hp =>
    nonempty p (arrange.mem_iff.mpr (List.mem_append_right _ hp))
  obtain ⟨a, b, ha, hb, hab, hn, hk⟩ := common_refinement left right hl hr same
  have label_eq : (a ++ b).map List.flatten = left ++ right := by simp [ha, hb]
  rw [← label_eq] at arrange
  obtain ⟨reordered, hlabels, hperm⟩ := lift_permutation _ arrange
  have perm : reordered.flatten.Perm (a.flatten ++ a.flatten) := by
    simpa only [List.flatten_append, ← hab] using hperm.flatten
  refine ⟨reordered.flatten, a.flatten, ?_, ?_, perm, ?_⟩
  · rw [List.flatten_flatten, hlabels, whole]
  · intro p hp
    have hpresent : p ∈ a.flatten ++ a.flatten := perm.mem_iff.mp hp
    rcases List.mem_append.mp hpresent with h | h <;> exact hn p h
  · have sizes := arrange.length_eq
    rw [label_eq, List.length_append] at sizes
    omega

#print axioms common_refinement
#print axioms cut_yields_paired_pieces

open Upper

def WindowList {α : Type} (w : Nat → α) (start size : Nat) : List α :=
  (List.range size).map (fun i => w (start + i))

@[simp] theorem windowList_length {α : Type} (w : Nat → α) (start size : Nat) :
    (WindowList w start size).length = size := by simp [WindowList]

private theorem windowList_append {α : Type} (w : Nat → α) (start n m : Nat) :
    WindowList w start (n + m) =
      WindowList w start n ++ WindowList w (start + n) m := by
  simp [WindowList, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

private theorem get_windowList {α : Type} (w : Nat → α) (start size i : Nat)
    (hi : i < (WindowList w start size).length) :
    (WindowList w start size)[i] = w (start + i) := by
  simp [WindowList]

private theorem equal_windowList {α : Type} {w : Nat → α} {x y len : Nat}
    (h : WindowList w x len = WindowList w y len) : EqualWindows w x y len := by
  intro k hk
  have hx : k < (WindowList w x len).length := by simpa using hk
  have hy : k < (WindowList w y len).length := by simpa using hk
  have hg := congrArg (fun l : List α => l[k]?) h
  change (WindowList w x len)[k]? = (WindowList w y len)[k]? at hg
  rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy] at hg
  simpa [get_windowList] using hg

private abbrev Located (α : Type) := Nat × List α

private def locate {α : Type} (offset : Nat) : List (List α) → List (Located α)
  | [] => []
  | p :: ps => (offset, p) :: locate (offset + p.length) ps

private def occupied {α : Type} (piece : Located α) : List Nat :=
  (List.range piece.2.length).map (piece.1 + ·)

private theorem locate_labels {α : Type} (offset : Nat) (pieces : List (List α)) :
    (locate offset pieces).map Prod.snd = pieces := by
  induction pieces generalizing offset with
  | nil => rfl
  | cons p ps ih => simp [locate, ih]

private theorem locate_positions {α : Type} (offset : Nat) (pieces : List (List α)) :
    (locate offset pieces).flatMap occupied =
      (List.range pieces.flatten.length).map (offset + ·) := by
  induction pieces generalizing offset with
  | nil => rfl
  | cons p ps ih =>
    simp [locate, occupied, ih, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

private def AtWindow {α : Type} (w : Nat → α) (start length : Nat) (p : Located α) : Prop :=
  0 < p.2.length ∧ p.1 + p.2.length ≤ length ∧
    p.2 = WindowList w (start + p.1) p.2.length

private theorem locate_window {α : Type} {w : Nat → α} {start length : Nat}
    (pieces : List (List α)) (offset : Nat) (hp : NonemptyPieces pieces)
    (whole : pieces.flatten = WindowList w (start + offset) length) :
    ∀ p ∈ locate offset pieces, AtWindow w start (offset + length) p := by
  induction pieces generalizing offset length with
  | nil => simp [locate]
  | cons p ps ih =>
    have sizes := congrArg List.length whole
    simp only [List.flatten_cons, List.length_append, windowList_length] at sizes
    have newLen : length = p.length + ps.flatten.length := by omega
    rw [newLen, windowList_append] at whole
    obtain ⟨h₁, h₂⟩ := List.append_inj whole (by simp)
    have nonempty : 0 < p.length := List.length_pos_iff.mpr (hp p (by simp))
    intro item mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨nonempty, by simp [newLen, Nat.add_assoc], h₁⟩
    · have same := ih (offset + p.length) (length := ps.flatten.length)
        (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (by simpa [Nat.add_assoc] using h₂) item rest
      simpa [newLen, Nat.add_assoc] using same

private def TwinAt {α : Type} (w : Nat → α) (start length : Nat) (tile : Twin) : Prop :=
  0 < tile.size ∧ tile.first < tile.second ∧ tile.second + tile.size ≤ length ∧
    EqualWindows w (start + tile.first) (start + tile.second) tile.size

private theorem zip_twins {α : Type} {w : Nat → α} {start length : Nat}
    (left right : List (Located α)) (words : left.map Prod.snd = right.map Prod.snd)
    (nodup : ((left ++ right).flatMap occupied).Nodup)
    (valid : ∀ p ∈ left ++ right, AtWindow w start length p) :
    ∃ tiles : List Twin, tiles.length = left.length ∧
      (tiles.flatMap Twin.positions).Perm ((left ++ right).flatMap occupied) ∧
      ∀ tile ∈ tiles, TwinAt w start length tile := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact ⟨[], rfl, .refl _, by simp⟩
    | cons r rs => simp at words
  | cons l ls ih =>
    cases right with
    | nil => simp at words
    | cons r rs =>
      obtain ⟨same, tail_words⟩ := List.cons.inj words
      have atL := valid l (by simp)
      have atR := valid r (by simp)
      have rotate : List.Perm (l :: r :: (ls ++ rs)) ((l :: ls) ++ (r :: rs)) :=
        List.perm_middle.symm.cons _
      have rotated_points :
          ((l :: r :: (ls ++ rs)).flatMap occupied).Perm (((l :: ls) ++ (r :: rs)).flatMap occupied) := by
        simpa only [List.flatMap_def] using (rotate.map occupied).flatten
      have nd := rotated_points.nodup_iff.mpr nodup
      have nd_tail : ((ls ++ rs).flatMap occupied).Nodup := by
        simp only [List.flatMap_cons] at nd
        exact (List.sublist_append_right _ _).nodup
          ((List.sublist_append_right _ _).nodup nd)
      have different : l.1 ≠ r.1 := by
        intro equal_start
        have lp : l.1 ∈ occupied l := by
          refine List.mem_map.mpr ⟨0, ?_, by simp⟩
          simpa using atL.1
        have rp : l.1 ∈ occupied r := by
          rw [equal_start]
          refine List.mem_map.mpr ⟨0, ?_, by simp⟩
          simpa using atR.1
        obtain ⟨before, after, parts⟩ := List.append_of_mem lp
        simp only [List.flatMap_cons, parts, List.append_assoc, List.cons_append] at nd
        have ndRest := (List.sublist_append_right _ _).nodup nd
        have absent := (List.nodup_cons.mp ndRest).1
        exact absent (by simp [rp])
      have words_eq : WindowList w (start + l.1) l.2.length =
          WindowList w (start + r.1) l.2.length := by rw [← atL.2.2, same, ← atR.2.2]
      obtain ⟨tiles, count, cover, good⟩ := ih rs tail_words nd_tail (by
        intro p hp
        apply valid p
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have length_eq : l.2.length = r.2.length := congrArg List.length same
      have add_pair
          (tile : Twin) (hvalid : TwinAt w start length tile)
          (hcover : tile.positions.Perm (occupied l ++ occupied r)) :
          ∃ out : List Twin, out.length = (l :: ls).length ∧
            (out.flatMap Twin.positions).Perm (((l :: ls) ++ (r :: rs)).flatMap occupied) ∧
            ∀ item ∈ out, TwinAt w start length item := by
        refine ⟨tile :: tiles, by simp [count], ?_, ?_⟩
        · apply List.Perm.trans _ rotated_points
          simpa only [List.flatMap_cons, List.append_assoc] using hcover.append cover
        · intro item present
          rcases List.mem_cons.mp present with rfl | old
          · exact hvalid
          · exact good item old
      by_cases order : l.1 < r.1
      · apply add_pair ⟨l.1, r.1, l.2.length⟩
        · exact ⟨atL.1, order, by simpa [length_eq] using atR.2.1, equal_windowList words_eq⟩
        · simp [Twin.positions, occupied, length_eq]
      · have before : r.1 < l.1 := by omega
        apply add_pair ⟨r.1, l.1, l.2.length⟩
        · exact ⟨atL.1, before, atL.2.1, equal_windowList words_eq.symm⟩
        · simpa [Twin.positions, occupied, length_eq] using
            (List.perm_append_comm (l₁ := occupied r) (l₂ := occupied l))

theorem paired_pieces_yield_paired_factor {α : Type} {w : Nat → α}
    {start length : Nat} (h : PairedPieces (WindowList w start length)) :
    PairedFactor w start length := by
  obtain ⟨pieces, twins, whole, nonempty, perm, count⟩ := h
  let positions := locate 0 pieces
  have labels := locate_labels 0 pieces
  have allPositions : positions.flatMap occupied = List.range length := by
    simpa [positions, whole] using locate_positions 0 pieces
  rw [← labels] at perm
  obtain ⟨reordered, rows, order⟩ := lift_permutation Prod.snd perm.symm
  let left := reordered.take twins.length
  let right := reordered.drop twins.length
  have append_eq : left ++ right = reordered := List.take_append_drop _ _
  have left_words : left.map Prod.snd = twins := by
    simp [left, List.map_take, rows]
  have right_words : right.map Prod.snd = twins := by
    simp [right, List.map_drop, rows]
  have left_size := congrArg List.length left_words
  simp only [List.length_map] at left_size
  have cover : ((left ++ right).flatMap occupied).Perm (List.range length) := by
    rw [append_eq, ← allPositions]
    simpa only [List.flatMap_def] using (order.map occupied).flatten
  have nodes := cover.nodup_iff.mpr List.nodup_range
  have valid : ∀ p ∈ left ++ right, AtWindow w start length p := by
    rw [append_eq]
    intro p h
    have subset := order.mem_iff.mp h
    simpa using locate_window pieces 0 nonempty (by simpa using whole) p subset
  obtain ⟨tiles, tile_count, tile_cover, tile_valid⟩ :=
    zip_twins left right (left_words.trans right_words.symm) nodes valid
  exact ⟨tiles, by omega, tile_cover.trans cover, tile_valid⟩

theorem block_word_avoids_cut_at {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} {width : Nat} (widthBound : width ≤ 22)
    (anchor : AnchoredAt width code next) (localAvoidance : LocalAvoidanceAt width code)
    {source : Nat → α} (distance : SourceDistance source) (start length : Nat) :
    ¬ CutWitness (WindowList (BlockWord code source) start length) 5 := by
  intro cut
  have positive : 0 < length := by
    obtain ⟨_, left, right, whole, _, _, order, equal, nonempty⟩ := cut
    have hleft := List.length_pos_iff.mpr nonempty
    have htotal := order.flatten.length_eq
    rw [whole, List.flatten_append, List.length_append, windowList_length, ← equal] at htotal
    omega
  exact block_word_avoids_paired_at widthBound anchor localAvoidance distance start length positive
    (paired_pieces_yield_paired_factor (cut_yields_paired_pieces cut))

/-- Every factor in a finite prefix is the window at its starting position. -/
theorem factor_is_window {α : Type} {w : Nat → α} {n : Nat} {factor : List α}
    (h : Factor factor (Prefix w n)) :
    ∃ start, factor = WindowList w start factor.length := by
  obtain ⟨before, after, form⟩ := h
  have form' : WindowList w 0 n = before ++ factor ++ after := by
    simpa [WindowList, Prefix] using form
  have sizes := congrArg List.length form'
  simp only [windowList_length, List.length_append] at sizes
  rw [sizes, Nat.add_assoc, windowList_append, windowList_append, Nat.zero_add] at form'
  simp only [List.append_assoc] at form'
  obtain ⟨_, middle⟩ := List.append_inj form' (by simp)
  obtain ⟨matchFactor, _⟩ := List.append_inj middle (by simp)
  exact ⟨before.length, matchFactor.symm⟩

theorem infinite_block_word_avoids_cut_at {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} {width : Nat} (widthBound : width ≤ 22)
    (anchor : AnchoredAt width code next) (localAvoidance : LocalAvoidanceAt width code)
    {source : Nat → α} (distance : SourceDistance source) :
    InfiniteAvoids (BlockWord code source) 5 := by
  intro size factor isFactor
  obtain ⟨start, window_eq⟩ := factor_is_window isFactor
  have avoids := block_word_avoids_cut_at widthBound anchor localAvoidance distance start factor.length
  intro cut
  exact avoids (window_eq ▸ cut)

theorem infinite_block_word_avoids_cut {α β : Type} {code : α → Nat → β}
    {next : Nat → Bool} (anchor : Anchored code next) (localAvoidance : LocalAvoidance code)
    {source : Nat → α} (distance : SourceDistance source) :
    InfiniteAvoids (BlockWord code source) 5 :=
  infinite_block_word_avoids_cut_at (by decide : 19 ≤ 22) anchor localAvoidance distance

#print axioms paired_pieces_yield_paired_factor
#print axioms block_word_avoids_cut_at
#print axioms infinite_block_word_avoids_cut
end Tangrams
