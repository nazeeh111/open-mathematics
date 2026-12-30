import RAMAudit
import RAMWalk

/-! Final interface for binary inputs. Padding is included in the
input length. The same code verifier covers every certificate,
including words that end in an incomplete symbol. -/

namespace PalletLoading.Waste.RAM

theorem padded (x : Binary.Input) (C d : ℕ) (positive : Binary.Positive (Binary.values x))
    (waste : let p := Binary.values x
             Audit.K p.W p.H p.a p.b p.n ≤ C*x.size^d) :
    let p := Binary.values x
    let M := 2332802*C^4*x.size^(d*4)
    RealPacks p.W p.H p.a p.b p.n ↔ ∃ code : List Bool,
      code.length≤M ∧ (Binary.verify x code).1=true ∧
      (Binary.verify x code).2.charge≤Binary.factor*(x.size+M+1)^8 := by
  let p := Binary.values x
  have w := positive
  obtain ⟨hA,hB,ha,hb,hn⟩ := w
  have agrees (v : List Bool) :
      (Binary.verify x v).1=(Binary.verify (Binary.pack p.W p.H p.a p.b p.n) v).1 := by
    rw [Binary.original_answer _ _ _ _ _ hA hB ha hb hn v,Binary.answer]
    exact if_pos positive
  constructor
  · intro fit
    obtain ⟨v,bits,ok⟩ := (Audit.all_waste hA hB ha hb hn).mp fit
    have pos : 0<Audit.K p.W p.H p.a p.b p.n :=
      lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
    have le : v.length≤2332802*C^4*x.size^(d*4) := by
      let k := Audit.K p.W p.H p.a p.b p.n
      change v.length≤2*(900*(6*k)^4+k) at bits
      have small : k≤k^4 := by
        simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤4)
      calc
        _ ≤ 2332802*k^4 := by
          rw [show 2*(900*(6*k)^4+k)=2332800*k^4+2*k by ring] at bits
          omega
        _ ≤ 2332802*(C*x.size^d)^4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left waste 4)
        _ = _ := by rw [mul_pow,← mul_assoc,← pow_mul]
    refine ⟨v,le,(agrees v).trans ok,?_⟩
    exact (Binary.every_code x v).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left le _) _) _))
  · rintro ⟨v,_,ok,_⟩
    exact (Binary.sound x v ok).2

theorem all_codes (x : Binary.Input) (v : List Bool) :
    let p := Binary.values x
    let r := Binary.verify x v
    (r.1=true → Binary.Positive p ∧ RealPacks p.W p.H p.a p.b p.n) ∧
    r.2.charge≤Binary.factor*(x.size+v.length+1)^8 :=
  ⟨Binary.sound x v,Binary.every_code x v⟩

#print axioms padded
#print axioms all_codes
#print axioms Queue.board_pass
#print axioms Audit.restricted
end PalletLoading.Waste.RAM
