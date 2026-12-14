import LengthTableau
import PinnedGrid

/-! Place the input variables at predetermined indices by prefixing
one tautological clause per bit. All other variable names, even the
unused ones left by renumbering, remain free. -/
namespace ThreeRows.Bounded.Tableau
open Bits Source Pins Stamps

def prefixTable (n T : Nat) : Table :=
  ⟨n,fun i j => (inputKey T i,decide (j=0))⟩

def extend (n T : Nat) (a : Table) := join (prefixTable n T) a

theorem prefix_ok (n T : Nat) (a : Table) (v : Valuation) :
    (extend n T a).holds v ↔ a.holds v := by
  rw [extend,join_iff]
  refine and_iff_right ?_
  intro i _
  cases e : v (inputKey T i)
  · exact ⟨1,by decide,e⟩
  · exact ⟨0,by decide,e⟩

theorem names_front (n T : Nat) (a : Table) {i k : Nat} (h : i < n) (b : k < 3) :
    (names (extend n T a).triples)[3*i + k]? = some (inputKey T i) := by
  have len : i < (extend n T a).size := by
    simp only [extend,join,prefixTable]
    omega
  rw [name_at _ i k (by rw [Table.length]; exact len) b,Table.raw,if_pos ⟨len,b⟩]
  simp [extend,join,prefixTable,h]

theorem first_index {l : List Nat} {i k : Nat} (h : i < l.length)
    (at_i : l[i]? = some k) (earlier : ∀ j, j < i → l[j]? ≠ some k) :
    l.idxOf k = i := by
  have up := (idx_seen l k i h).mp ⟨i,Nat.lt_succ_self _,at_i⟩
  by_cases e : i = 0
  · omega
  have lo : i-1 < l.idxOf k := by
    apply Classical.byContradiction
    intro a
    obtain ⟨j,hj,he⟩ := (idx_seen l k (i-1) (by omega)).mpr a
    exact earlier j (by omega) he
  omega

theorem position (n T : Nat) (a : Table) {i : Nat} (h : i < n) :
    (names (extend n T a).triples).idxOf (inputKey T i) = 3*i := by
  apply first_index
  · rw [Source.size,Table.length,extend,join]
    dsimp only [prefixTable]; omega
  · exact names_front n T a h (k := 0) (by decide)
  · intro j hj e
    have earlier := names_front n T a (i := j/3) (k := j%3) (by omega) (by omega)
    rw [Nat.div_add_mod,e] at earlier
    have bad := Option.some.inj earlier
    simp only [inputKey,Key.id] at bad
    omega

theorem address {l : List Nat} {k : Nat} (h : k ∈ l) :
    l[l.idxOf k]? = some k := by
  have b := List.idxOf_lt_length h
  obtain ⟨j,hj,e⟩ := (idx_seen l k (l.idxOf k) b).mpr (Nat.lt_irrefl _)
  have u := (idx_seen l k j (by omega)).mp ⟨j,by omega,e⟩
  rwa [show j = l.idxOf k by omega] at e

def sites {t : Nat} (w : Word) : Setting t := fun i =>
  if i.val % 3 = 0 then w[i.val/3]? else none

theorem at_site (w : Word) {t : Nat} (i : Fin t) (j : Fin w.size) (e : i.val = 3*j.val) :
    sites w i = some w[j.val] := by
  unfold sites
  rw [if_pos (by omega),show i.val / 3 = j.val by omega,Array.getElem?_eq_getElem j.isLt]

theorem site_index (w : Word) {t : Nat} (i : Fin t) {b : Bool} (h : sites w i = some b) :
    ∃ j : Fin w.size, i.val = 3*j.val ∧ w[j.val] = b := by
  unfold sites at h
  split at h
  · rename_i e
    by_cases u : i.val/3 < w.size
    · rw [Array.getElem?_eq_getElem u] at h
      exact ⟨⟨_,u⟩,by dsimp; omega,Option.some.inj h⟩
    · rw [Array.getElem?_eq_none (by omega)] at h
      contradiction
  · contradiction

theorem pin_input (w : Word) (T : Nat) (a : Table) :
    (∃ v, a.holds v ∧ Writes w T v) ↔
    Possible (rename (extend w.size T a).triples) (sites w) := by
  let s := (extend w.size T a).triples
  have len : w.size ≤ s.length := by
    unfold s
    rw [Table.length]
    simp [extend,join,prefixTable]
  constructor
  · rintro ⟨v,h,read⟩
    have ok := (prefix_ok w.size T a v).mpr h
    refine ⟨fun i => v ((names s)[i.val]?.getD 0),?_,?_⟩
    · intro j
      obtain ⟨k,hk,t⟩ := ok j.val (by rw [← Table.length]; exact j.isLt)
      refine ⟨⟨k,hk⟩,?_⟩
      have addr := address (occurs s j ⟨k,hk⟩)
      change v ((names s)[(names s).idxOf (literal s j ⟨k,hk⟩).1]?.getD 0) =
        (literal s j ⟨k,hk⟩).2
      rw [addr]
      dsimp only [s]
      rw [Table.lit]
      exact t
    · intro i b hi
      obtain ⟨j,e,d⟩ := site_index w i hi
      have addr := names_front w.size T a j.isLt (k := 0) (by decide)
      dsimp only [s]
      rw [Nat.add_zero] at addr
      rw [e,addr]
      exact (read j).trans d
  · rintro ⟨v,models,pins⟩
    let u := fun k => if hi : (names s).idxOf k < 3*s.length then
      v ⟨(names s).idxOf k,hi⟩ else false
    refine ⟨u,(prefix_ok w.size T a u).mp ?_,?_⟩
    · intro j hj
      have h : j < s.length := by unfold s; rwa [Table.length]
      obtain ⟨k,hk⟩ := models ⟨j,h⟩
      refine ⟨k.val,k.isLt,?_⟩
      have key := Table.lit (extend w.size T a) ⟨j,h⟩ k
      change literal s ⟨j,h⟩ k = (extend w.size T a).entry j k.val at key
      unfold TrueAt u
      rw [← key,dif_pos (fits s ⟨j,h⟩ k)]
      exact hk
    · intro i
      have loc : (names s).idxOf (inputKey T i.val) = 3*i.val := position _ _ _ i.isLt
      have good : (names s).idxOf (inputKey T i.val) < 3*s.length := by omega
      dsimp only [u]
      rw [dif_pos good]
      exact pins _ _ (at_site w _ i loc)

end ThreeRows.Bounded.Tableau
