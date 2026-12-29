import ChargeSix

/-! Article-only checks of the expression index and the public statements.
These checks are downstream from the fixed RAM tree. -/
namespace PalletLoading.Waste.RAM.Article
open Binary

def idx {α : Type} [Width α] {i : ℕ} (_ : Reg α i) := i

theorem rank_expression (W H a b n : ℕ) :
    idx (front W H a b n)=20160101560*inputBits W H a b n+58128304599 := by
  unfold idx
  omega

def coefficient := 4096*(512*400000000000^2+1)^2
def linear := 65*200000000000

theorem scale (x : Input) (v : List Bool) :
    let (ok,t) := Binary.verify x v
    let y := values x
    let J := x.size+v.length+1
    (ok=true → Positive y ∧ RealPacks y.W y.H y.a y.b y.n) ∧
      t.steps≤coefficient*J^4 ∧ t.bits≤linear*J ∧
      t.charge≤coefficient*linear^2*J^6 := by
  let j := x.size+v.length+1
  have e : 512*(400000000000*j)^2+1≤(512*400000000000^2+1)*j^2 := by
    rw [mul_pow,← mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.pow_pos (by unfold j; omega : 0<j)) _
  have h := (Audit.bounds x v).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2))
  refine ⟨(all_codes x v).1,?_,Sharp.width x v,Sharp.charge x v⟩
  exact h.trans (le_of_eq (by unfold coefficient j; ring))

theorem restricted (x : Input) (C d : ℕ) (pos : Positive (values x))
    (waste : let p := values x
             Audit.K p.W p.H p.a p.b p.n≤C*x.size^d) :
    let p := values x
    let M := 2332802*C^4*x.size^(4*d)
    RealPacks p.W p.H p.a p.b p.n ↔ ∃ v : List Bool,
      v.length≤M ∧ (Binary.verify x v).1=true ∧
      (Binary.verify x v).2.charge≤coefficient*linear^2*(x.size+M+1)^6 := by
  have eq := padded x C d pos waste
  dsimp only at eq ⊢
  rw [mul_comm 4 d]
  constructor
  · intro fit
    obtain ⟨v,len,ok,_⟩ := eq.mp fit
    refine ⟨v,len,ok,?_⟩
    exact (scale x v).2.2.2.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left len _) _) _))
  · rintro ⟨v,_,ok,_⟩
    exact (Binary.sound x v ok).2

#check @PalletLoading.RealPacks
#check @PalletLoading.Waste.kernel_spec
#check @PalletLoading.Waste.verify_iff
#check @PalletLoading.Waste.RAM.uniform
#check @PalletLoading.Waste.RAM.Audit.bounds
#check @PalletLoading.Waste.RAM.Audit.correctness
#check @PalletLoading.Waste.RAM.Audit.all_waste
#check @PalletLoading.Waste.RAM.Audit.restricted
#check @PalletLoading.Waste.RAM.padded
#check @PalletLoading.Waste.RAM.Queue.board_pass
#check @Sharp.width
#check @Sharp.charge
#check @scale
#check @restricted
#print axioms restricted
#print axioms rank_expression
#print axioms scale
end PalletLoading.Waste.RAM.Article
