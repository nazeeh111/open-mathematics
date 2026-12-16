import Serialized

/-!
Verification on explicit words. A witness consists of one bounded rank
per cell in row-major order. Invalid words and witnesses are rejected.
-/
namespace ThreeRows

def accepts (word : Array Nat) : Prop :=
  let n := (word.size+3)/5
  0 < n ∧ word.size = 5*n-3 ∧ (∀ b ∈ word, b = 0 ∨ b = 1) ∧
    ∃ below, MapFolding.ValidStack (Physical.readLabels n word) below

namespace Witness
open MapFolding Physical

def ranks (n : Nat) (hn : 0 < n) (z : Array Nat) (x : Cell n) : Fin (3*n) :=
  ⟨(z[index x]?.getD 0) % (3*n), Nat.mod_lt _ (by omega)⟩

def encode {n : Nat} (hn : 0 < n) (r : Cell n → Fin (3*n)) :=
  Array.ofFn (fun i : Fin (3*n) => (r (vertex hn i.val)).val)

theorem bounded {n} (hn : 0 < n) (r : Cell n → Fin (3*n)) :
    (encode hn r).size = 3*n ∧ ∀ v ∈ encode hn r, v < 3*n := by
  refine ⟨by simp [encode],?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hv
  simp only [encode, Array.getElem_ofFn]
  exact Fin.isLt _

theorem recover {n} (hn : 0 < n) (r : Cell n → Fin (3*n)) :
    ranks n hn (encode hn r) = r := by
  funext x
  apply Fin.ext
  have hx : index x < (encode hn r).size := by
    rw [(bounded hn r).1]
    have hr := x.1.isLt
    unfold index
    have row : x.1.val = 0 ∨ x.1.val = 1 ∨ x.1.val = 2 := by omega
    rcases row with h|h|h <;> rw [h] <;> omega
  simp only [ranks, Array.getElem?_eq_getElem hx]
  simp [encode,Nat.mod_eq_of_lt (r x).isLt]

def wellFormed (n : Nat) (w z : Array Nat) :=
  w.size = 5*n-3 ∧ (∀ b ∈ w, b = 0 ∨ b = 1) ∧
  z.size = 3*n ∧ ∀ v ∈ z, v < 3*n

instance (n w z) : Decidable (wellFormed n w z) := by unfold wellFormed; infer_instance

def verify (w z : Array Nat) : Bool :=
  let n := (w.size+3)/5
  if hn : 0 < n then
    decide (wellFormed n w z) && check (readLabels n w) (ranks n hn z)
  else false

theorem verify_iff (w : Array Nat) : accepts w ↔ ∃ z, verify w z = true := by
  unfold accepts verify
  dsimp only
  by_cases hn : 0 < (w.size+3)/5
  · simp only [dif_pos hn, Bool.and_eq_true, decide_eq_true_eq, wellFormed]
    constructor
    · rintro ⟨_,width,bits,ok⟩
      obtain ⟨r,h⟩ := (exists_rank_iff_validStack _).mpr ok
      exact ⟨encode hn r,⟨width,bits,bounded hn r⟩,by rwa [recover]⟩
    · rintro ⟨z,⟨width,bits,_⟩,ok⟩
      exact ⟨hn,width,bits,(exists_rank_iff_validStack _).mp ⟨_,ok⟩⟩
  · simp [hn]

theorem linear (w z : Array Nat) (h : verify w z) :
    z.size = 3 * ((w.size+3)/5) ∧ z.size ≤ 2*w.size ∧ ∀ a ∈ z, a < z.size := by
  unfold verify at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨width,_,size,vals⟩ := h.1
    exact ⟨size,by omega,by rw [size]; exact vals⟩
  · contradiction

end Witness
end ThreeRows
