import Golay

/-! Independent lower bounds on the number of checked lags. The witnesses
are actual binary rows. No assumption about the two mask tables is used. -/
namespace LagNecessity
open Golay
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

def Tests (n : Nat) (m : Int) (L : List Nat) : Prop :=
  ∀ x y : Row, binary n x → binary n y →
    (∀ k : Nat, 0 < k → k < n → (corr n k x + corr n k y) % m = 0) →
      ∃ k ∈ L, 0 < k ∧ k < n ∧ (corr n k x + corr n k y) % (2*m) ≠ 0

structure Example where
  x : Nat
  y : Nat
  support : List Nat

def pop : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => x%2+pop m (x/2)

private theorem sum_pop (m x : Nat) :
    ((List.range m).map fun i => if x.testBit i then (-1:Int) else 1).sum =
      (m:Int) - 2*pop m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    simp only [Function.comp_def,Nat.testBit_succ,ih,pop,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega

def score (n k x : Nat) : Int :=
  ((n-k : Nat) : Int) - 2*pop (n-k) (x ^^^ (x >>> k))

theorem score_corr (n k x : Nat) : score n k x = corr n k (rowA x) := by
  unfold score corr
  rw [← sum_pop]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm k i]
  unfold rowA
  cases x.testBit i <;> cases x.testBit (i+k) <;> decide

def passes (n : Nat) (m : Int) (w : Example) : Bool :=
  (List.range (n-1)).all fun i =>
    let k := i+1
    let v := score n k w.x + score n k w.y
    decide (v%m=0) && (decide (v%(2*m)≠0) == w.support.contains k)

theorem is_sign (n z : Nat) : binary n (rowA z) := by
  intro i _
  unfold rowA
  split <;> simp

theorem mustHit {L : List Nat} {n : Nat} {m : Int}
    (test : Tests n m L) (w : Example) (ok : passes n m w = true) :
    ∃ k ∈ L, k ∈ w.support := by
  have h (k : Nat) (pos : 0<k) (lt : k<n) :
      (corr n k (rowA w.x) + corr n k (rowA w.y)) % m = 0 ∧
      ((corr n k (rowA w.x) + corr n k (rowA w.y)) % (2*m) ≠ 0 ↔
        k ∈ w.support) := by
    have t := List.all_eq_true.mp ok (k-1) (List.mem_range.mpr (by omega))
    simp only [show k-1+1=k by omega, score_corr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at t
    refine ⟨t.1, ?_⟩
    simpa only [decide_eq_true_eq, List.contains_iff_mem] using
       (congrArg (fun z : Bool => z = true) t.2).to_iff
  obtain ⟨k,mem,p,q,bad⟩ := test _ _ (is_sign n w.x) (is_sign n w.y)
    (fun k p q => (h k p q).1)
  exact ⟨k,mem,(h k p q).2.mp bad⟩

def Separate (a b : Example) : Prop :=
  ∀ k ∈ a.support, k ∉ b.support

instance (a b : Example) : Decidable (Separate a b) := by
  unfold Separate
  infer_instance

theorem bound (ws : List Example) (L : List Nat)
    (disjoint : ws.Pairwise Separate)
    (hits : ∀ w ∈ ws, ∃ k ∈ L, k ∈ w.support) : ws.length ≤ L.length := by
  induction ws generalizing L with
  | nil => simp
  | cons w rest ih =>
    obtain ⟨k,mem,hk⟩ := hits w (by simp)
    obtain ⟨first,others⟩ := List.pairwise_cons.mp disjoint
    have aux : rest.length ≤ (L.erase k).length := by
      apply ih _ others
      intro v hv
      obtain ⟨j,inL,hj⟩ := hits v (List.mem_cons_of_mem _ hv)
      have ne : j ≠ k := by
        rintro rfl
        exact first v hv _ hk hj
      exact ⟨j,(List.mem_erase_of_ne ne).mpr inL,hj⟩
    rw [List.length_erase_of_mem mem] at aux
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

def case82_1 : Example :=
  ⟨0x3d961c2697d2e796d187, 0x3c269e3d96ad2e796d187, [2]⟩
private theorem case82_1_ok : passes 82 16 case82_1 = true := by decide +kernel

def case82_2 : Example :=
  ⟨0x3862c179d2fa590d7a6f0, 0x79d3e862d2a590d7a6f0, [4]⟩
private theorem case82_2_ok : passes 82 16 case82_2 = true := by decide +kernel

def case82_3 : Example :=
  ⟨0x28cac17b73f84c0d7a3b2, 0x17353e848c284c0d7a3b2, [14]⟩
private theorem case82_3_ok : passes 82 16 case82_3 = true := by decide +kernel

def case82_4 : Example :=
  ⟨0x2973c168c3f87b2d784d2, 0x168c3e973c287b2d784d2, [20]⟩
private theorem case82_4_ok : passes 82 16 case82_4 = true := by decide +kernel

def case82_5 : Example :=
  ⟨0x2962c179c3f8790d7a6d2, 0x169d3e863c28790d7a6d2, [28]⟩
private theorem case82_5_ok : passes 82 16 case82_5 = true := by decide +kernel

def case82_6 : Example :=
  ⟨0x2bd961c26bf82e796d182, 0x14269e3d94282e796d182, [34]⟩
private theorem case82_6_ok : passes 82 16 case82_6 = true := by decide +kernel

def case82_7 : Example :=
  ⟨0x28f861d2f3f84a596f0b2, 0x17079e2d0c284a596f0b2, [6,22,30]⟩
private theorem case82_7_ok : passes 82 16 case82_7 = true := by decide +kernel

def case82_8 : Example :=
  ⟨0x28d0c17073f84f4d7b5b2, 0x172f3e8f8c284f4d7b5b2, [16,18,24]⟩
private theorem case82_8_ok : passes 82 16 case82_8 = true := by decide +kernel

def case82_9 : Example :=
  ⟨0x1d462b9d467e9c163e9c1, 0x22b9d462b9d69c163e9c1, [3,12,21,27,36]⟩
private theorem case82_9_ok : passes 82 16 case82_9 = true := by decide +kernel

def case82_10 : Example :=
  ⟨0x317171717143a3a3a3a3a, 0x2424242426f6f6f6f6f6, [10,26,42,58,74]⟩
private theorem case82_10_ok : passes 82 16 case82_10 = true := by decide +kernel

def examples82 : List Example := [
  case82_1, case82_2, case82_3, case82_4, case82_5,
  case82_6, case82_7, case82_8, case82_9, case82_10]

theorem minimum82 (L : List Nat) (h : Tests 82 16 L) : 10 ≤ L.length := by
  change (examples82).length ≤ L.length
  apply bound
  · decide +kernel
  intro v mem
  apply mustHit h
  simp only [examples82, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case82_1_ok
  · exact case82_2_ok
  · exact case82_3_ok
  · exact case82_4_ok
  · exact case82_5_ok
  · exact case82_6_ok
  · exact case82_7_ok
  · exact case82_8_ok
  · exact case82_9_ok
  · exact case82_10_ok

#print axioms minimum82

def case164_1 : Example :=
  ⟨0xe18b69e74b569bc79643c3d961c2697d2e796d187, 0x1e749618b4a9643869bc03d961c2697d2e796d187, [2]⟩
private theorem case164_1_ok : passes 164 32 case164_1 = true := by decide +kernel

def case164_2 : Example :=
  ⟨0xf65eb09a54b4617cb9e3862c179d2fa590d7a6f0, 0xf09a14f65ab4b9e83461f862c179d2fa590d7a6f0, [4]⟩
private theorem case164_2_ok : passes 164 32 case164_2 = true := by decide +kernel

def case164_3 : Example :=
  ⟨0x4dc5eb0321431217cacea8cac17b73f84c0d7a3b2, 0xb23a14fcdebcede8353168cac17b73f84c0d7a3b2, [14]⟩
private theorem case164_3_ok : passes 164 32 case164_3 = true := by decide +kernel

def case164_4 : Example :=
  ⟨0x4b21eb4de143ce97c316a973c168c3f87b2d784d2, 0xb4de14b21ebc31683ce96973c168c3f87b2d784d2, [20]⟩
private theorem case164_4_ok : passes 164 32 case164_4 = true := by decide +kernel

def case164_5 : Example :=
  ⟨0x4b65eb09e143c617cb96a962c179c3f8790d7a6d2, 0xb49a14f61ebc39e834696962c179c3f8790d7a6d2, [28]⟩
private theorem case164_5_ok : passes 164 32 case164_5 = true := by decide +kernel

def case164_6 : Example :=
  ⟨0x418b69e741429bc79642abd961c26bf82e796d182, 0xbe749618bebd643869bd6bd961c26bf82e796d182, [34]⟩
private theorem case164_6_ok : passes 164 32 case164_6 = true := by decide +kernel

def case164_7 : Example :=
  ⟨0x4d0f69a521430b479e0ea8f861d2f3f84a596f0b2, 0xb2f0965adebcf4b861f168f861d2f3f84a596f0b2, [6,22,30]⟩
private theorem case164_7_ok : passes 164 32 case164_7 = true := by decide +kernel

def case164_8 : Example :=
  ⟨0x4dadeb2f21431f17cf4ea8d0c17073f84f4d7b5b2, 0xb25214d0debce0e830b168d0c17073f84f4d7b5b2, [16,18,24]⟩
private theorem case164_8_ok : passes 164 32 case164_8 = true := by decide +kernel

def case164_9 : Example :=
  ⟨0x8397c68396b9d462b9d45d462b9d467e9c163e9c1, 0x7c68397c69462b9d462b9d462b9d467e9c163e9c1, [3,12,21,27,36]⟩
private theorem case164_9_ok : passes 164 32 case164_9 = true := by decide +kernel

def case164_10 : Example :=
  ⟨0x6f6f6f6f6f6424242424317171717143a3a3a3a3a, 0x90909090909bdbdbdbdbf17171717143a3a3a3a3a, [10,26,42,58,74]⟩
private theorem case164_10_ok : passes 164 32 case164_10 = true := by decide +kernel

def case164_11 : Example :=
  ⟨0x54ab6867a89b5497986774cb3438073bf4cbc7f80, 0xfe01c2cd0231fe3d32cdde619e92ad915e616d52a, [8]⟩
private theorem case164_11_ok : passes 164 32 case164_11 = true := by decide +kernel

def case164_12 : Example :=
  ⟨0x649b5857a89b64a7a857740bf4f8c73bf40b0738c, 0xce31f2fd0231ce0d02fddea15e526d915ea1ad926, [40]⟩
private theorem case164_12_ok : passes 164 32 case164_12 = true := by decide +kernel

def case164_13 : Example :=
  ⟨0x649b6867a89b5497a857740bf438073bf4cbc738c, 0xce31c2cd0231fe3d02fddea15e92ad915e616d926, [56]⟩
private theorem case164_13_ok : passes 164 32 case164_13 = true := by decide +kernel

def case164_14 : Example :=
  ⟨0x6457949b6897a86b64577408c7cbf43bc7383408c, 0xcefd3e31c23d02c1cefddea26d615e916d929ea26, [68]⟩
private theorem case164_14_ok : passes 164 32 case164_14 = true := by decide +kernel

def case164_15 : Example :=
  ⟨0x649b945ba89ba46ba857740bf7c8f73bf7083738c, 0xce313ef102310ec102fddea15d625d915da29d926, [32,48,60]⟩
private theorem case164_15_ok : passes 164 32 case164_15 = true := by decide +kernel

def examples164 : List Example := [
  case164_1, case164_2, case164_3, case164_4, case164_5,
  case164_6, case164_7, case164_8, case164_9, case164_10,
  case164_11, case164_12, case164_13, case164_14, case164_15]

theorem minimum164 (L : List Nat) (h : Tests 164 32 L) : 15 ≤ L.length := by
  change (examples164).length ≤ L.length
  apply bound
  · decide +kernel
  intro v mem
  apply mustHit h
  simp only [examples164, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case164_1_ok
  · exact case164_2_ok
  · exact case164_3_ok
  · exact case164_4_ok
  · exact case164_5_ok
  · exact case164_6_ok
  · exact case164_7_ok
  · exact case164_8_ok
  · exact case164_9_ok
  · exact case164_10_ok
  · exact case164_11_ok
  · exact case164_12_ok
  · exact case164_13_ok
  · exact case164_14_ok
  · exact case164_15_ok

#print axioms minimum164

end LagNecessity
