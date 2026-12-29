import PowerInterval00
import PowerInterval26
import PowerInterval41
import PowerInterval45
import PowerInterval49
import PowerInterval53
import PowerInterval56
import PowerInterval57
import PowerInterval58
import PowerInterval59
import PowerInterval60
import PowerInterval61
import PowerInterval62
import PowerInterval63
import PowerInterval64
import PowerInterval65
import PowerInterval66

/-!
Combine checked coordinates of the two-variable identity. The initial
segments use direct expansions. The remaining certificates collect
multipliers of each row before taking their XOR. The criterion for
the resulting equation is the same in every range.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option exponentiation.threshold 512

open Grid Batch

theorem segments : (List.range 26).all (segment coordinateCheck 268 4) = true := by
  rw [show List.range 26 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
      13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] by decide +kernel]
  simp only [List.all_cons, List.all_nil,
      relation0, relation1, relation2, relation3, relation4, relation5,
      relation6, relation7, relation8, relation9, relation10, relation11,
      relation12, relation13, relation14, relation15, relation16, relation17,
      relation18, relation19, relation20, relation21, relation22, relation23,
      relation24, relation25] <;> rfl

theorem initial {n : Nat} (h : n < 104) : Certified n := by
  intro hn
  have h1 := List.all_eq_true.mp segments (n/4) (List.mem_range.mpr (by omega))
  unfold segment at h1
  have h2 : n%4 < min 4 (268-n/4*4) := by omega
  have e := List.all_eq_true.mp h1 (n%4) (List.mem_range.mpr h2)
  have h3 : coordinateCheck n = true := by
    change coordinateCheck (n%4+n/4*4) = true at e
    rwa [show n%4+n/4*4 = n by omega] at e
  rw [coordinateCheck,dif_pos hn] at h3
  exact ⟨expansion ⟨n,hn⟩,h3⟩

theorem certified_all (n : Nat) (hn : n < 268) : Certified n := by
  by_cases h104 : n < 104
  · exact initial h104
  by_cases h164 : n < 164
  · exact block26 (Nat.le_of_not_lt h104) h164
  by_cases h180 : n < 180
  · exact block41 (Nat.le_of_not_lt h164) h180
  by_cases h196 : n < 196
  · exact block45 (Nat.le_of_not_lt h180) h196
  by_cases h212 : n < 212
  · exact block49 (Nat.le_of_not_lt h196) h212
  by_cases h224 : n < 224
  · exact block53 (Nat.le_of_not_lt h212) h224
  by_cases h228 : n < 228
  · exact range56 (Nat.le_of_not_lt h224) h228
  by_cases h232 : n < 232
  · exact range57 (Nat.le_of_not_lt h228) h232
  by_cases h236 : n < 236
  · exact range58 (Nat.le_of_not_lt h232) h236
  by_cases h240 : n < 240
  · exact range59 (Nat.le_of_not_lt h236) h240
  by_cases h244 : n < 244
  · exact range60 (Nat.le_of_not_lt h240) h244
  by_cases h248 : n < 248
  · exact range61 (Nat.le_of_not_lt h244) h248
  by_cases h252 : n < 252
  · exact range62 (Nat.le_of_not_lt h248) h252
  by_cases h256 : n < 256
  · exact range63 (Nat.le_of_not_lt h252) h256
  by_cases h260 : n < 260
  · exact range64 (Nat.le_of_not_lt h256) h260
  by_cases h264 : n < 264
  · exact range65 (Nat.le_of_not_lt h260) h264
  exact range66 (Nat.le_of_not_lt h264) hn

theorem checked (i : Index) :
    ∃ s, ready binary binarySquare rows i s = true :=
  certified_all i.val i.isLt i.isLt

#print axioms checked

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
