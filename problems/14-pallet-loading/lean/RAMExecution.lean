import RAMFront
import RAMParse
import RAMAccount

/-! Quadratic bit-cost RAM verification. The certificate parser
and the arithmetic front end run on every input. All costs below
are in the stated model. The complexity claim has no dependency
on a compiler's treatment of these Lean definitions. -/
namespace PalletLoading.Waste.RAM

variable {A B a b n : ℕ}

def run (A B a b n : ℕ) (code : List Bool) : Bool × Trace :=
  let p := front A B a b n
  let g := Scan.check p.val.2 p.val.1 code
  (g.1,(p.trace.join g.2).addressed)

theorem run_eq (A B a b n : ℕ) (code : List Bool) :
    (run A B a b n code).1=verify A B a b n code := by
  simpa only [run,front_val] using (Scan.check_eq A B a b n code).1

theorem rank_le (n : ℕ) : n+1≤rank n :=
  Nat.le_mul_of_pos_left _ (by decide : 0<200000000000)

theorem rank_mono {x y : ℕ} (h : x≤y) : rank x≤rank y :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)

private theorem rank_room (L m : ℕ) :
    m+1≤rank (L+m) ∧ (m+1)^2≤cap (rank (L+m)) := by
  have le := (Nat.add_le_add_right (Nat.le_add_left m L) 1).trans (rank_le _)
  exact ⟨le,(Nat.pow_le_pow_left le 2).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<512))⟩

theorem run_account (ha : 0<a) (hb : 0<b) (hn : 0<n) (code : List Bool) :
    let j := inputBits A B a b n+code.length
    Account (cap (rank j)) (run A B a b n code).2 := by
  let L := inputBits A B a b n
  let k := rank (L+code.length)
  let p := front A B a b n
  let g := Scan.check (parameter A B a b n) (kernel A B a b n) code
  have step := (Scan.check_eq A B a b n code).2
  have scans := Quick.inspect_bound (A:=A) (B:=B) ha hb hn code
  have cost : g.2.steps≤24*(code.length+1)+24+8*(300*(code.length+1)^4) :=
    step.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ scans) _)
  obtain ⟨m,sq⟩ := rank_room L code.length
  have le : rank L≤k := rank_mono (Nat.le_add_right _ _)
  have pos : 0<k := (Nat.succ_pos _).trans_le m
  have upper := front_limit A B a b n
  have raw := upper.2.2
  have geo : Fits (8*(k+1)) g.2.peak :=
    Scan.check_peak pos (raw.1.up le) (raw.2.up le) ((count_fit _).up m)
  have q := account (s:=p.trace) (t:=g.2) sq (cap_big k)
    (upper.1.trans (cap_mono le)) (upper.2.1.up (cap_mono le)) cost geo
  simpa only [run,front_val,p,g,k,L] using q

def constant := multiplier 200000000000

/-- The degree-eight estimate counts signed bits and address bits
for every candidate, even malformed codes or early rejections. -/
theorem run_charge (ha : 0<a) (hb : 0<b) (hn : 0<n) (code : List Bool) :
    (run A B a b n code).2.charge≤constant*(inputBits A B a b n+code.length+1)^8 :=
  account_polynomial (c:=200000000000) (l:=inputBits A B a b n+code.length)
    (run_account ha hb hn code)

theorem sound (ha : 0<a) (hb : 0<b) (hn : 0<n) {code : List Bool}
    (ok : (run A B a b n code).1=true) : RealPacks A B a b n := by
  rw [run_eq] at ok
  exact verify_sound ha hb hn ok

theorem polynomial_verifier (ha : 0<a) (hb : 0<b) (hn : 0<n) (C d : ℕ)
    (waste : parameter A B a b n≤C*inputBits A B a b n^d) :
    let L := inputBits A B a b n
    let M := 2332802*C^4*L^(d*4)
    RealPacks A B a b n ↔ ∃ code : List Bool, code.length≤M ∧
      (run A B a b n code).1=true ∧ (run A B a b n code).2.charge≤constant*(L+M+1)^8 := by
  constructor
  · intro fit
    obtain ⟨v,small,yes⟩ := (polynomial_waste ha hb hn C d waste).mp fit
    refine ⟨v,small,(run_eq _ _ _ _ _ _).trans yes,?_⟩
    exact (run_charge ha hb hn v).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left small _) _) _))
  · rintro ⟨v,_,ok,_⟩
    exact sound ha hb hn ok

#print axioms run_eq
#print axioms run_account
#print axioms run_charge
#print axioms sound
#print axioms polynomial_verifier
end PalletLoading.Waste.RAM
