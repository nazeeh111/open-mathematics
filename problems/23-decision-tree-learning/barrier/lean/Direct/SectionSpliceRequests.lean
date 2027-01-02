import Direct.SectionSpliceList
import Direct.SectionSpliceReplay

/-!
# Target labels needed by one anchor

Every positive-word test asks for the two endpoint labels. A mask test
asks for three such pairs per row. Detecting changing event bits uses two
pairs. Decoding a proposed support again uses three pairs per bit and row.
The input sets below batch all rows of each test, including duplicate
requests only once.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I J A : Type} [Fintype I] [Fintype J] {f g : Event I}
    {W : J → Input (I ⊕ I)} {order : List I} {i : I} {w : Input I} {U : Finset I}

def Replies (f g : Event I) (S : Finset (Input I)) := ∀ x ∈ S, f x = g x

theorem Replies.left {S T : Finset (Input I)} (h : Replies f g (S ∪ T)) : Replies f g S :=
  fun x hx => h x (mem_union_left _ hx)

theorem Replies.right {S T : Finset (Input I)} (h : Replies f g (S ∪ T)) : Replies f g T :=
  fun x hx => h x (mem_union_right _ hx)

theorem Replies.part {S : Finset A} {Q : A → Finset (Input I)} (h : Replies f g (S.biUnion Q))
    {a : A} (ha : a ∈ S) : Replies f g (Q a) :=
  fun x hx => h x (mem_biUnion.mpr ⟨a, ha, hx⟩)

theorem Replies.row [Fintype A] {Q : A → Finset (Input I)} (h : Replies f g (univ.biUnion Q))
    (a : A) : Replies f g (Q a) := h.part (mem_univ _)

variable [DecidableEq I]

def endpoints (i : I) (x : Input I) : Finset (Input I) :=
  {pin i false x, pin i true x}

theorem Replies.edge (h : Replies f g (endpoints i w)) :
    Splice.edge f i w = Splice.edge g i w :=
  congrArg₂ Bool.xor (h _ (mem_insert_self _ _))
    (h _ (mem_insert_of_mem (mem_singleton_self _)))

def seed (W : J → Input (I ⊕ I)) (i : I) :=
  univ.biUnion fun k => endpoints i (first (W k))

theorem Replies.positive [LinearOrder J] (h : Replies f g (seed W i)) :
    Splice.positive W (Splice.edge f i) = Splice.positive W (Splice.edge g i) := by
  have eq (k : J) := (h.row k).edge
  simp only [Splice.positive, eq]

def track (W : J → Input (I ⊕ I)) (i : I) :=
  univ.biUnion fun j : I => univ.biUnion fun k =>
    endpoints i (pin j false (first (W k))) ∪ endpoints i (pin j true (first (W k)))

theorem Replies.visible (h : Replies f g (track W i)) :
    Splice.visible W (Splice.edge f i) = Splice.visible W (Splice.edge g i) := by
  funext j
  have eq (k : J) :
      Splice.edge (Splice.edge f i) j (first (W k)) =
      Splice.edge (Splice.edge g i) j (first (W k)) := by
    have both := (h.row j).row k
    exact congrArg₂ Bool.xor both.left.edge both.right.edge
  simp only [Splice.visible, eq]

def probes (i : I) (t : Finset I × Finset I) (z : Input (I ⊕ I)) :=
  let y := second z
  let x := splice (t.1 ∪ t.2) (first z) y
  endpoints i x ∪ endpoints i y ∪ endpoints i (splice t.1 x y)

theorem Replies.test {t : Finset I × Finset I} {z : Input (I ⊕ I)}
    (h : Replies f g (probes i t z)) :
    Splice.test (Splice.edge f i) t.1 t.2 z = Splice.test (Splice.edge g i) t.1 t.2 z :=
  congrArg₂ Bool.and (congrArg₂ Bool.and h.left.left.edge h.left.right.edge)
    (congrArg Bool.not h.right.edge)

def masks (W : J → Input (I ⊕ I)) (order : List I) (f : Event I) (i : I) : Finset (Input I) :=
  (transcript (sampled W (edge f i)) order).toFinset.biUnion fun t =>
    univ.biUnion fun k => probes i t (W k)

theorem Replies.masks (h : Replies f g (Splice.masks W order f i)) :
    Same (sampled W (Splice.edge f i)) (sampled W (Splice.edge g i))
      (transcript (sampled W (Splice.edge f i)) order) := by
  intro t ht
  have eq (k : J) := ((h.part (List.mem_toFinset.mpr ht)).row k).test
  simp only [sampled, eq]

theorem masks_replay (h : Replies f g (masks W order f i)) :
    masks W order f i = masks W order g i := by
  rw [masks, masks, transcript_replay h.masks]

theorem supports_replay (ht : Replies f g (track W i)) (hm : Replies f g (masks W order f i))
    (k : ℕ) : supports W order (edge f i) k = supports W order (edge g i) k := by
  simp only [supports, proper, ht.visible, table_replay hm.masks]

def readings (W : J → Input (I ⊕ I)) (i : I) (w : Input I) (U : Finset I) :=
  univ.biUnion fun j : I => univ.biUnion fun k =>
    let x := first (W k)
    endpoints j x ∪ endpoints i (splice U w (pin j false x)) ∪
      endpoints i (splice U w (pin j true x))

theorem names_replay (h : Replies f g (readings W i w U)) :
    names W f i w U = names W g i w U := by
  ext j
  have eq (k : J) : observed f (fun x => edge f i (splice U w x)) j (first (W k)) =
      observed g (fun x => edge g i (splice U w x)) j (first (W k)) := by
    have three := (h.row j).row k
    exact congrArg₂ Bool.and (congrArg₂ Bool.and three.left.left.edge three.left.right.edge)
      three.right.edge
  simp only [names, mem_filter, eq]

end Direct.Section.Splice
