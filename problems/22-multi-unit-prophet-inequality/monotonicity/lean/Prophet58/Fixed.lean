import Prophet58.Ternary

/-! A law that disproves comparison before taking the infima. -/

namespace Prophet58
noncomputable section
namespace Ternary

def uniform : Ternary := ⟨1/3, by norm_num, by norm_num⟩

theorem no_slot (L : Law) (n : ℕ) : online L n 0 = 0 := by cases n <;> rfl
theorem no_time (L : Law) (k : ℕ) : online L 0 k = 0 := by rfl

theorem uniform_online :
    online uniform.law 4 2 = 26/9 ∧ online uniform.law 5 2 = 256/81 := by
  simp only [show (5:ℕ) = .succ 4 by rfl, show (4:ℕ) = .succ 3 by rfl,
    show (3:ℕ) = .succ 2 by rfl, show (2:ℕ) = .succ 1 by rfl,
    show (1:ℕ) = .succ 0 by rfl,bellman,no_slot,no_time]
  norm_num [uniform,r,max_def]

theorem uniform_prophet :
    prophet uniform.law 4 2 = 250/81 ∧ prophet uniform.law 5 2 = 272/81 := by
  rw [uniform.layers,uniform.layers]
  norm_num [uniform,q,r,Beta.capped]

theorem fixed_law_increase :
    ∃ L : Law, online L 4 2 / prophet L 4 2 < online L 5 2 / prophet L 5 2 := by
  use uniform.law
  rw [uniform_online.1,uniform_online.2,uniform_prophet.1,uniform_prophet.2]
  norm_num

end Ternary
end
end Prophet58
