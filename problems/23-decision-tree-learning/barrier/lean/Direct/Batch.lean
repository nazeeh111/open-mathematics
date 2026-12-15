import Direct.Short

/-! A complete batch on binary coordinates, with an arbitrary extra
set of coordinates. The word lengths are parameters. A counting
lemma supplies codes for all q = 2m buckets and q*m owners. -/

namespace Direct.Batch
open Pivots Slots Graphs Finset UniformBarrier
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5000

variable {m h b d : ℕ} {J : Type}

abbrev Owner (m : ℕ) := Side m × Fin m
abbrev Address (m : ℕ) := Side m × Finset (Side m)

structure Codes (m b d : ℕ) where
  proposal : Address m ↪ Input (Fin b)
  label : Owner m ↪ Input (Fin d)

theorem codes (cap : (m+m)*2^(m+m) ≤ 2^b) (name : (m+m)*m ≤ 2^d) :
    Nonempty (Codes m b d) := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Address m) ≤ Fintype.card (Input (Fin b)) by
      simpa [Address,Side,Input,Fintype.card_fun] using cap)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Owner m) ≤ Fintype.card (Input (Fin d)) by
      simpa [Owner,Side,Input,Fintype.card_fun] using name)
  exact ⟨⟨p,l⟩⟩

abbrev Wire (m h b d : ℕ) (J : Type) :=
  (Pos m × Fin (2*h)) ⊕ (Pos m × Fin d) ⊕ (Owner m × Fin b) ⊕ J

def sig (i : Pos m) (j : Fin (2*h)) : Wire m h b d J := .inl (i,j)
def out (i : Pos m) (j : Fin d) : Wire m h b d J := .inr (.inl (i,j))
def req (i : Owner m) (j : Fin b) : Wire m h b d J := .inr (.inr (.inl (i,j)))

def signalsBlock (m h b d : ℕ) (J : Type) :
    Blocks (Pos m) (Wire m h b d J) h where
  whole i := univ.image (sig i)
  observe i := univ.image (fun j : Fin h => sig i ⟨j.val,by omega⟩)
  length i := by
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a z e
    simpa [sig] using e
  width i := by
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a z e
    apply Fin.ext
    simpa [sig,Fin.mk.injEq] using e
  disjoint i j ne := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,e⟩ := mem_image.mp hy
    exact ne (Prod.mk.inj (Sum.inl.inj e)).1.symm
  subset i := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

def touched (P : Finset (Wire m h b d J)) :=
  univ.filter fun i : Pos m => (∃ j, sig i j ∈ P) ∨ (∃ j, out i j ∈ P)

def clean (P : Finset (Wire m h b d J)) (u : Owner m) := ∀ j, req u j ∉ P

def reads (r : Rank m) (e : Codes m b d) (x : Input (Wire m h b d J))
    (u : Owner m) : Prop :=
  ∃ a : Term m,
    (∀ j, x (req u j) = e.proposal (a.bucket,a.half) j) ∧
    satisfied r a (signals (signalsBlock m h b d J) x) ∧
    ∀ j, x (out (first a) j) = e.label u j

theorem only_one {r : Rank m} {e : Codes m b d} {x : Input (Wire m h b d J)}
    {u v : Owner m} (left : reads r e x u) (right : reads r e x v) : u = v := by
  obtain ⟨a,_,pa,la⟩ := left
  obtain ⟨c,_,pc,lc⟩ := right
  obtain rfl := conflict pa pc
  exact e.label.injective (funext fun j => (la j).symm.trans (lc j))

def setWords (z : Input (Wire m h b d J)) (e : Codes m b d)
    (a : Term m) (u : Owner m) : Input (Wire m h b d J)
  | .inl v => z (.inl v)
  | .inr (.inl (_,j)) => e.label u j
  | .inr (.inr (.inl (_,j))) => e.proposal (a.bucket,a.half) j
  | .inr (.inr (.inr i)) => z (.inr (.inr (.inr i)))

/-- If an uncharged owner remains, the price of forcing its test is
at most the sum of the private proposal length, the routing length
and the bit widths of the at most 6q logical signals. -/
theorem force_owner {r : Rank m} (short : ∀ a, (watch r a).card ≤ 6*(m+m))
    (e : Codes m b d) (pos : 0 < m)
    {C : Finset (Input (Wire m h b d J))} {P : Finset (Wire m h b d J)}
    (safe : Protected (signalsBlock m h b d J) C P)
    (few : (touched P).card < (m+m)*m) (u : Owner m) (live : clean P u) :
    ∃ (T : Finset (Wire m h b d J)) (p : Input (Wire m h b d J)),
      T.card ≤ b+d+6*(m+m)*(2*h) ∧ (∀ i ∈ T, i ∉ P) ∧
      ∀ x ∈ C, Agrees T x p → reads r e x u := by
  let D := signalsBlock m h b d J
  obtain ⟨a,miss⟩ := room pos (touched P) few
  have clear : ∀ i ∈ positive a, ∀ z ∈ D.whole i, z ∉ P := by
    intro i hi z hz bad
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact disjoint_left.mp miss hi (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨j,bad⟩⟩)
  have free : ∀ j, out (first a) j ∉ P := by
    intro j bad
    exact disjoint_left.mp miss (route_in a)
      (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨j,bad⟩⟩)
  obtain ⟨T,z,sub,size,pins,force⟩ := force_signals D r a clear safe
  let X : Finset (Wire m h b d J) := univ.image (req u)
  let Y : Finset (Wire m h b d J) := univ.image (out (first a))
  refine ⟨X ∪ Y ∪ T,setWords z e a u,?_,?_,?_⟩
  · have nx : X.card ≤ b := card_image_le.trans (by simp)
    have ny : Y.card ≤ d := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le X Y).trans (Nat.add_le_add nx ny))
      (size.trans (Nat.mul_le_mul_right _ (short a))))
  · intro i hi
    rcases mem_union.mp hi with hxy|ht
    · rcases mem_union.mp hxy with hx|hy
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact live j
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact free j
    exact pins i ht
  intro x hx agree
  refine ⟨a,?_,force x hx ?_,?_⟩
  · intro j
    exact agree _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))))
  · intro i hi
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (sub hi)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    exact agree _ (mem_union_right _ hi)
  intro j
  exact agree _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))

end
end Direct.Batch
