import Barrier.Decision

open Finset

namespace UniformBarrier.Coins

open Validation

variable {S B : Type} [Fintype S] [Fintype B] {R : ℕ}

/-- Any enumeration will do. The implementation uses mixed radices. -/
def decode (positive : 0 < Fintype.card S) (e : Fin (Fintype.card S) ≃ S)
    (i : Fin R) : S :=
  e ⟨i.val % Fintype.card S, Nat.mod_lt _ positive⟩

def run (positive : 0 < Fintype.card S) (e : Fin (Fintype.card S) ≃ S)
    (p : S × B → Bool) (z : Fin R × B) : Bool :=
  p (decode positive e z.1, z.2)

theorem multiplicity (positive : 0 < Fintype.card S)
    (e : Fin (Fintype.card S) ≃ S) (p : S × B → Bool) (R : ℕ) :
    count (run (R := R) positive e p) ≤ count p * (R / Fintype.card S + 1) := by
  let N := Fintype.card S
  let q := R / N + 1
  let ok := univ.filter fun z => p z = true
  let aug := fun z : Fin R × B => ((decode positive e z.1,z.2),
    (⟨z.1.val / N,Nat.lt_succ_of_le (Nat.div_le_div_right z.1.isLt.le)⟩ : Fin q))
  have eq : (ok ×ˢ (univ : Finset (Fin q))).card = count p * q := by simp [ok, count]
  change (univ.filter fun z : Fin R × B => run positive e p z = true).card ≤ count p * q
  rw [← eq]
  apply card_le_card_of_injOn aug
  · exact fun z hz => mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, mem_univ _⟩
  intro x _ y _ heq
  have hd : x.1.val / N = y.1.val / N := congrArg (fun z => z.2.val) heq
  have ha : decode positive e x.1 = decode positive e y.1 := congrArg (fun z => z.1.1) heq
  have hmod : x.1.val % N = y.1.val % N := congrArg Fin.val (e.injective ha)
  refine Prod.ext (Fin.ext ?_) (congrArg (fun z => z.1.2) heq)
  have hx := Nat.mod_add_div x.1.val N
  rw [hd, hmod, Nat.mod_add_div] at hx
  exact hx.symm

theorem rare (positive : 0 < Fintype.card S) (e : Fin (Fintype.card S) ≃ S)
    (p : S × B → Bool) (big : 24 * Fintype.card S ≤ R)
    (h : 4 * count p ≤ Fintype.card (S × B)) :
    3 * count (run (R := R) positive e p) ≤ Fintype.card (Fin R × B) := by
  rw [Fintype.card_prod] at h ⊢
  rw [Fintype.card_fin]
  have hlim : Fintype.card S * (R / Fintype.card S + 1) ≤ R + Fintype.card S := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (Fintype.card S) (R / Fintype.card S)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  linarith only [multiplicity positive e p R, Nat.mul_le_mul_right (R / Fintype.card S + 1) h,
    Nat.mul_le_mul_right (Fintype.card B) hlim, Nat.mul_le_mul_right (Fintype.card B) big,
    Nat.zero_le (Fintype.card S * Fintype.card B)]

theorem common (positive : 0 < Fintype.card S) (e : Fin (Fintype.card S) ≃ S)
    (p : S × B → Bool) (big : 24 * Fintype.card S ≤ R)
    (h : 3 * Fintype.card (S × B) ≤ 4 * count p) :
    2 * Fintype.card (Fin R × B) ≤ 3 * count (run (R := R) positive e p) := by
  have hn : 4 * count (fun z => !p z) ≤ Fintype.card (S × B) := by
    have := count_complement p
    omega
  have hr := rare positive e _ big hn
  change 3 * count (fun z => !run (R := R) positive e p z) ≤ _ at hr
  have := count_complement (run (R := R) positive e p)
  omega

end UniformBarrier.Coins

namespace UniformBarrier.Game

open UniformBarrier.Validation
set_option synthInstance.maxSize 4096

variable {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] (G : Game V E Y)

abbrev Bits (w a n v : ℕ) := Fin (2^w) × Validation.Pair (Fin (2^a)) n v

omit [DecidableEq E] [Fintype Y] [DecidableEq Y] [Inhabited Y] in
theorem sample_pos {m : ℕ} (me : 0 < Fintype.card E) :
    0 < Fintype.card (Fin m → G.Draw) := by
  rw [Fintype.card_fun]
  exact Nat.pow_pos (G.draw_pos me)

/-- End-to-end finite implication with a fixed number of fair bits for
sampling, learner coins and validation. The input enumeration is arbitrary. -/
theorem fair_decision {a w : ℕ} {k h K T m t u b B l p W D n r v : ℕ}
    (nv : 0 < Fintype.card V) (me : 0 < Fintype.card E)
    (mp : 0 < m) (ht : 0 < T) (pl : 0 < l) (pb : 0 < b)
    (group_space : 3*Fintype.card V ≤ k*h)
    (loads : m = Fintype.card V*4*t) (values : m = (32*T^2)*4*u)
    (gc : 24*k ≤ 2^(h*t)) (vc : 24*(Fintype.card Y)^(3*Fintype.card V) ≤ 2^u)
    (budget : 8*K*(16*t*h) ≤ m*T)
    (capacity : k * (Fintype.card Y)^h * 2^b ≤ p*B)
    (rare : 2 * (m * 4^Fintype.card Y) ≤ 2^B)
    (room : (16*t*h)*4^Fintype.card Y ≤ 2^b*l)
    (width : (8*b+B)*(2*Fintype.card Y^h)+B ≤ W)
    (mark : D ≤ K*b) (cost : 8*D*l ≤ m)
    (allow : 4*D*((16*t*h)*4^Fintype.card Y) ≤ m*h)
    (space : rawCap k (Fintype.card Y) h m B b + 1 ≤ n)
    (fit : 2 * (2^(8*b*k+k) * (1+W*(1+2*Fintype.card Y^h*2^(8*b))^h)^(p*l)) ≤ n)
    (clock : 4*n^r ≤ 2^D) (precision : 256*4*2^W < n)
    (steps : n = 16*v)
    (big : 24 * Fintype.card (Fin m → G.Draw) ≤ 2^w)
    (e : Fin (Fintype.card (Fin m → G.Draw)) ≃ (Fin m → G.Draw)) :
    0 < Fintype.card (Bits w a n v) ∧
    ∃ (group : G.Clone → Fin k) (make : Game G.Clone (Fin m) Y → Input (Fin n) → Bool),
      (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
      Encodes group T r (16*t*h) make ∧
      ∀ L : Learner n (Fin (2^a)), Learns L → Capped L r →
        (G.Solved → 2 * Fintype.card (Bits w a n v) ≤
          3 * count (Coins.run (R := 2^w) (G.sample_pos me) e (G.vote (v := v) make L))) ∧
        (G.Tiny T → 3 * count (Coins.run (R := 2^w) (G.sample_pos me) e
          (G.vote (v := v) make L)) ≤ Fintype.card (Bits w a n v)) := by
  obtain ⟨_, group, make, size, encodes, test⟩ :=
    G.decision (A := Fin (2^a)) nv me mp ht pl pb group_space loads values gc vc
      budget capacity rare room width mark cost allow space fit clock precision steps
  refine ⟨Fintype.card_pos, group, make, size, encodes, ?_⟩
  intro L learns cap
  obtain ⟨hy, hn⟩ := test L learns cap
  exact ⟨fun h => Coins.common _ e _ big (hy h), fun h => Coins.rare _ e _ big (hn h)⟩

end UniformBarrier.Game
