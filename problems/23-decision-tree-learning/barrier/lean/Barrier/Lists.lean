import Barrier.Proof

open Finset
open scoped BigOperators

namespace UniformBarrier

abbrev Slot (R : Type) (b : ℕ) := R × Color b

variable {R J E : Type} [DecidableEq R] [Fintype J] [DecidableEq J] {b : ℕ}

/-- The incidence system and the colors determine a list at every slot. -/
def contents (a : J → Finset R) (c : J → R → Color b) (s : Slot R b) : Finset J :=
  univ.filter fun j => s.1 ∈ a j ∧ c j s.1 = s.2

namespace System

variable [DecidableEq E] (G : System R J E b)
  (χ : Input (Block b) → Color b) (base : Color b → Input (Block b))

def readBits (b : ℕ) (E : Type) [DecidableEq E] (C : Finset R) :
    Finset (Wire R E b) :=
  (C ×ˢ (univ : Finset (Block b))).image Sum.inl

def proposes (x : Input (Wire R E b)) (r : R) : Slot R b := (r, χ (word x r))

def listed (h : ℕ) (s : Slot R b) (x : Input (Wire R E b)) : Prop :=
  ∃ j ∈ contents G.members G.color s, G.Pass χ base h j x

/-- A loss can only leave a successful event in the common part of the lists. -/
def Comparison (s t : Slot R b) (e : E) (v : Bool) : Prop :=
  ∀ j ∈ contents G.members G.color s, j ∉ contents G.members G.color t →
      e ∈ G.aux j ∧ G.value j e ≠ v

omit [DecidableEq J] [DecidableEq E] in
theorem lost {s t : Slot R b} {e : E} {v : Bool} (hc : G.Comparison s t e v)
    {h : ℕ} (x : Input (Wire R E b)) (hs : G.listed χ base h s x)
    (hv : x (.inr e) = v) : G.listed χ base h t x := by
  obtain ⟨j, hj, hjp⟩ := hs
  refine ⟨j, ?_, hjp⟩
  by_contra hn
  obtain ⟨hm, hd⟩ := hc j hj hn
  exact hd ((hjp.2.2 e hm).symm.trans hv)

omit [DecidableEq J] in
theorem retention (C : Finset R)
    (cover : ∀ j, ∃ r ∈ C, r ∈ G.members j)
    {x a : Input (Wire R E b)} (hx : Agrees (readBits b E C) x a)
    {j : J} {h : ℕ} (pass : G.Pass χ base h j x) :
    ∃ s ∈ C.image (proposes χ a), G.listed χ base h s x := by
  obtain ⟨r,hr,hmem⟩ := cover j
  have eq : word a r = word x r := by
    funext i
    exact (hx (.inl (r,i)) (mem_image_of_mem _
      (mem_product.mpr ⟨hr, mem_univ i⟩))).symm
  refine ⟨_, mem_image_of_mem _ hr, j, mem_filter.mpr ⟨mem_univ _, hmem, ?_⟩, pass⟩
  exact (pass.1 r hmem).symm.trans (congrArg χ eq.symm)

theorem upper {C : Type} [Fintype C] [DecidableEq C] {w W k h l : ℕ}
    (cluster : Slot R b → C)
    (contest : ∀ s t, s ≠ t → cluster s = cluster t →
      ∃ e v, G.Comparison s t e v ∧ G.Comparison t s e (!v))
    (limit : ∀ s, (contents G.members G.color s).card ≤ l)
    (hrows : ∀ j, (G.members j).card ≤ w)
    (width : ∀ j, (G.members j).card * (8*b) + (G.aux j).card ≤ W)
    (U : Finset R) (hU : U.card ≤ k) (cover : ∀ j, ∃ r ∈ U, r ∈ G.members j) :
    Builds (fun x => G.oracle χ base h x = true)
      (2^(8*b*k+k) * (1+W*(1+w*2^(8*b))^h)^(Fintype.card C*l)) := by
  let F := G.Pass χ base h
  let L := 1+W*(1+w*2^(8*b))^h
  have hp : 1 ≤ L := Nat.le_add_right _ _
  have singleTree : ∀ j, Builds (F j) L :=
    fun j => G.single χ base h j (hrows j) ((G.support_size j).trans (width j))
  let H := G.listed χ base h
  have localTree : ∀ s, Builds (H s) (L^l) := fun s => builds_mono
    (build_union F (contents G.members G.color s) L (fun j _ => singleTree j))
    (Nat.pow_le_pow_right hp (limit s)) (fun _ => Iff.rfl)
  have compete : ∀ s t, s ≠ t → cluster s = cluster t →
      ∃ i v, (∀ x, H s x → x i = v → H t x) ∧ (∀ x, H t x → x i = !v → H s x) := by
    intro s t hn he
    obtain ⟨e,v,hs,ht⟩ := contest s t hn he
    exact ⟨Sum.inr e, v, G.lost χ base hs, G.lost χ base ht⟩
  have after : ∀ a, ∃ t : Tree (Wire R E b), t.leaves ≤ 2^k*(L^l)^Fintype.card C ∧
      ∀ x, True → Agrees (readBits b E U) x a →
      (t.run x = true ↔ G.oracle χ base h x = true) := by
    intro a
    obtain ⟨t,ht,he⟩ := tournament H (U.image (proposes χ a)) cluster compete
      (Nat.pow_pos hp) localTree
    refine ⟨t, ht.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (card_image_le.trans hU))), ?_⟩
    intro x _ hx
    rw [he, G.oracle_spec]
    constructor
    · rintro ⟨_, _, j, _, hj⟩
      exact ⟨j, hj⟩
    rintro ⟨j,hj⟩
    exact G.retention χ base U cover hx hj
  obtain ⟨t,ht,he⟩ := read_on (readBits b E U) (fun _ => True)
    (fun x => G.oracle χ base h x = true) _ after
  have hb : (readBits b E U).card ≤ 8*b*k := by
    unfold readBits
    apply card_image_le.trans
    rw [card_product, card_univ, mul_comm (8*b) k]
    simpa [Block] using Nat.mul_le_mul_right (8*b) hU
  refine ⟨t,ht.trans ?_, fun x => he x trivial⟩
  rw [← mul_assoc, ← pow_add, ← pow_mul, mul_comm l (Fintype.card C)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hb k))

end System
end UniformBarrier
