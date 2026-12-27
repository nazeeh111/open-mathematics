import Direct.RelayLive

/-! A premature stop excludes all missed pivotal settings. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {G : Finset I} {C K x y : I → Bool}
  {t : Test I} {j : I} {V q : ℕ} {w : I → ℕ}

/-- A fork with two open continuations need not occur in the cutoff
case. It is enough to exhibit a pivotal setting of the missing slot. -/
theorem overflow (cost : ∀ z, 2^(t.toll C z)*(∏ i ∈ t.seen z, w i) ≤ 2*V)
    (pos : ∀ i, 1 ≤ w i)
    (giant : V ≤ 2^(3*q)*w j)
    (spent : 3*q+2 ≤ t.paid C K x)
    (prefix_eq : ∀ i ∈ t.front K x, x i = y i)
    (live : t.pivot y j) : False := by
  have m := Test.paid_for live
  have high : w j ≤ ∏ i ∈ t.seen y, w i := by
    simpa using (prod_le_prod_of_subset_of_one_le' (f := w)
      (singleton_subset_iff.mpr m) (fun k _ _ => pos k))
  have n := spent.trans (Test.extend (C := C) prefix_eq).2
  have a := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) n) high).trans (cost y)
  rw [pow_add] at a
  have g := pos j
  have p : 0 < 2^(3*q)*w j := by positivity
  have e : 2^(3*q)*2^2*w j = 4*(2^(3*q)*w j) := by ring
  rw [e] at a
  omega

def contrary (G : Finset I) : Test I → (I → Bool) → Prop
  | .stop _, _ => True
  | .ask i b u, x => (i ∈ G → x i ≠ b) ∧ contrary G (u (x i)) x

theorem opposite_count (anti : ∀ i ∈ G, C i = true)
    (h : contrary G t x) : ((t.seen x) ∩ G).card ≤ t.toll C x := by
  induction t with
  | stop v => simp [Test.seen,Test.toll]
  | ask i b u ih =>
    rw [contrary] at h
    have s := ih (x i) h.2
    rw [Test.seen,Test.toll]
    by_cases a : i ∈ G
    · rw [if_pos ⟨anti i a,h.1 a⟩]
      have inc : insert i ((u (x i)).seen x) ∩ G ⊆ insert i (((u (x i)).seen x) ∩ G) := by
        intro j m
        simp only [mem_inter,mem_insert] at m ⊢
        tauto
      exact (card_le_card inc).trans ((card_insert_le _ _).trans (by omega))
    have inc : insert i ((u (x i)).seen x) ∩ G ⊆ ((u (x i)).seen x) ∩ G := by
      intro j m
      obtain ⟨s',g⟩ := mem_inter.mp m
      exact mem_inter.mpr ⟨(mem_insert.mp s').resolve_left (by rintro rfl;exact a g),g⟩
    exact (card_le_card inc).trans (s.trans (Nat.le_add_left ..))

end Direct.Relay
