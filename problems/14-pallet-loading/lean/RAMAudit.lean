import RAMTotal

/-! Public bounds without the internal resource abbreviations.
The arithmetic circuit has one fixed expression for all inputs.
The verifier consumes five binary strings and a binary certificate. -/

namespace PalletLoading.Waste.RAM.Audit

variable {A B a b n : ℕ}

def K (A B a b n : ℕ) :=
  let g := a.gcd b
  max 1 ((A/g)*(B/g)-n*((a/g)*(b/g)))

private theorem parameter_eq (A B a b n : ℕ) : parameter A B a b n=K A B a b n := by
  unfold parameter slack normal K
  dsimp only
  rcases le_total (a/a.gcd b) (b/a.gcd b) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm (b/a.gcd b)]

theorem fixed_program : Fixed (fun p => front p.W p.H p.a p.b p.n) := uniform

theorem bounds (x : Binary.Input) (code : List Bool) :
    let T := (Binary.verify x code).2
    let J := x.size + code.length + 1
    let V := 512*(400000000000*J)^2
    T.steps≤4096*(V+1)^2 ∧ T.bits≤32*(V+1) ∧
    T.steps*T.bits^2≤4194304*(512*400000000000^2+1)^4*J^8 := by
  have h := Binary.account x code
  exact ⟨h.actions,h.signed,Binary.every_code x code⟩

theorem correctness (x : Binary.Input) (code : List Bool)
    (accepted : (Binary.verify x code).1=true) :
    let q := Binary.values x
    0<q.W ∧ 0<q.H ∧ 0<q.a ∧ 0<q.b ∧ 0<q.n ∧ RealPacks q.W q.H q.a q.b q.n := by
  obtain ⟨⟨w,h,u,v,t⟩,proof⟩ := Binary.sound x code accepted
  exact ⟨w,h,u,v,t,proof⟩

theorem all_waste (hW : 0<A) (hH : 0<B) (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    let x := Binary.pack A B a b n
    let k := K A B a b n
    RealPacks A B a b n ↔ ∃ code : List Bool, code.length≤2*(900*(6*k)^4+k) ∧
      (Binary.verify x code).1=true := by
  simp only [Binary.original_answer _ _ _ _ _ hW hH ha hb hn]
  simpa only [parameter_eq] using verify_iff (A:=A) (B:=B) ha hb hn

theorem restricted (hW : 0<A) (hH : 0<B) (ha : 0<a) (hb : 0<b) (hn : 0<n) (C d : ℕ)
    (waste : K A B a b n≤C*inputBits A B a b n^d) :
    let L := inputBits A B a b n
    let M := 2332802*C^4*L^(d*4)
    let x := Binary.pack A B a b n
    x.size=L ∧ (RealPacks A B a b n ↔ ∃ code : List Bool, code.length≤M ∧
      (Binary.verify x code).1=true ∧
      (Binary.verify x code).2.charge≤4194304*(512*400000000000^2+1)^4*(L+M+1)^8) := by
  rw [← parameter_eq] at waste
  exact ⟨Binary.pack_length _ _ _ _ _,Binary.polynomial hW hH ha hb hn C d waste⟩

#print axioms fixed_program
#print axioms bounds
#print axioms correctness
#print axioms all_waste
#print axioms restricted
end PalletLoading.Waste.RAM.Audit
