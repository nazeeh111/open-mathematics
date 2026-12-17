import Direct.OverlapScan
import Direct.NormalDialogue
import Direct.Uniform

/-! Two independently sampled programs face the same balanced oracle.
Every attempted assignment is checked against every input clause. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section
namespace Direct.Normal

open Parameters
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 1800000

variable {m c r k v b a : ℕ} {s : Parameters}
    {E : s.Vectors m} {cs : Fin c → Clause (Fin m)}

theorem precision {n w : ℕ} (power : ∃ d, n = 2^d) (low : 4*2^w < n) :
    8*2^w ≤ n := by
  obtain ⟨d,rfl⟩ := power
  rw [show (4:ℕ) = 2^2 by decide,←pow_add] at low
  have g : 2+w < d := lt_of_not_ge (fun h =>
    not_le_of_gt low (Nat.pow_le_pow_right (by decide) h))
  rw [show (8:ℕ) = 2^3 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem clock {n K : ℕ} (size : 2 ≤ n)
    (room : 4*n^(leafExponent (r+1) n) ≤ 2^K) : 8*n^(leafExponent r n) ≤ 2^K := by
  have eq : leafExponent (r+1) n = leafExponent r n + 1 := by unfold leafExponent; omega
  rw [eq,pow_succ] at room
  linarith only [room,Nat.mul_le_mul_left (n^(leafExponent r n)) size]

variable (π : Protocol E cs) {A : Type} (P : A → Program s.n) (r : ℕ)

/-- One scan for each term of the output, ignoring logically irrelevant bits. -/
def attempt (d : s.Ω) (j : A) :=
  let out := Program.truncate P r (π.oracle d) j
  Direct.search cs (π.matrix d) (scan (π.place d) out)

def both (z : s.Tapes A) := attempt π P r z.1 z.2.1 <|> attempt π P r z.1 z.2.2

theorem count_checks (d : s.Ω) (h : Form (Fin s.n)) :
    (trials (π.matrix d) (scan (π.place d) h)).length = h.terms.length * 2^s.j := by
  rw [trials_size,scan_length]

theorem valid (z : s.Tapes A) {x} (hit : both π P r z = some x) :
    ∀ i, Sat (cs i) x := by
  have check : ∀ d j y, attempt π P r d j = some y → ∀ i, Sat (cs i) y :=
    fun _ _ _ h => never_wrong _ _ _ h
  unfold both at hit
  cases first : attempt π P r z.1 z.2.1 with
  | none =>
    rw [first] at hit
    exact check _ _ _ hit
  | some y =>
    rw [first] at hit
    change some y = some x at hit
    obtain rfl := Option.some.inj hit
    exact check _ _ _ first

variable [Fintype A]
theorem single (h : s.Margins c) (prec : 8*2^s.W ≤ s.n) (allowed : 8*s.n^r ≤ 2^s.K)
    (learner : Program.qualifies P r) (sat : ∃ x, ∀ i, Sat (cs i) x)
    (d : s.Ω) (hd : good d) :
    2 * Fintype.card A ≤ 3 * count (fun j => (attempt π P r d j).isSome) := by
  have q := learner _ (π.balanced d) (π.realizes h d sat)
  refine q.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j hj
  obtain ⟨t,ans,len,err⟩ := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  let G := instanceAt E d
  obtain ⟨_,_,cover⟩ := G.complete cs s.z sat
  have live : ∀ i, (G.incidence cs s.z i).Nonempty := by
    intro i
    obtain ⟨u,_,hu⟩ := cover i
    exact ⟨u,hu⟩
  obtain ⟨U,seen,cost,meet⟩ := capture (π.place d) (G.incidence cs s.z)
    (G.frequency cs s.z) (W := s.W) (by simpa only [Fintype.card_fin] using h.width)
    live (room E cs h d) prec t ((Nat.mul_le_mul_left _ len).trans allowed) err
  obtain ⟨y,hy⟩ := G.recipe_solves cs U _ (π.recipe d hd U cost) h.paths.blockRoom
    h.paths.clauseRoom meet
  have check := find_from cs (π.matrix d) (scan (π.place d) t) U seen y hy
  simpa only [attempt,Program.truncate,ans,if_pos len] using check

theorem probability (h : s.Margins c) (prec : 8*2^s.W ≤ s.n) (allowed : 8*s.n^r ≤ 2^s.K)
    (learner : Program.qualifies P r) (sat : ∃ x, ∀ i, Sat (cs i) x) :
    22 * Fintype.card (s.Tapes A) ≤ 27 * count (fun z => (both π P r z).isSome) := by
  apply average_tries _ _ (bad_draws h)
  intro d hd
  have event : good d := by
    by_contra no
    exact hd (mem_filter.mpr ⟨mem_univ _,no⟩)
  have join : ∀ v w : Option (Fin m → Bit), (v <|> w).isSome = (v.isSome || w.isSome) := by
    intro v w; cases v <;> rfl
  simpa only [both,join,twice] using two_tries _ (single π P r h prec allowed learner sat d event)

variable {r}
def Interactive (E : s.Vectors m) (cs : Fin c → Clause (Fin m)) (r v b : ℕ) : Prop :=
  Nonempty (Protocol E cs) ∧ ∀ π : Protocol E cs, ∀ k : ℕ,
    Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
    ∀ e : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
      ∀ P : Fin (2^k) → Program s.n,
        (∀ z x, both π P r (e z) = some x → ∀ i, Sat (cs i) x) ∧
        (Program.qualifies P r → (∃ x, ∀ i, Sat (cs i) x) →
          22 * Fintype.card (s.SeedSpace v b k) ≤
            27 * count (fun z => (both π P r (e z)).isSome))

theorem from_scale (scale : Scale m (r+1) s v b a) (code : Correctable E)
    (few : c ≤ (2*m)^3) (cs : Fin c → Clause (Fin m)) :
    Interactive E cs (leafExponent r s.n) v b := by
  have h := scale.all c few
  have pr := precision scale.dimension h.precision
  have pos : 0 < 2^s.W := Nat.pow_pos (by decide)
  have size : 2 ≤ s.n := by omega
  have cap := clock size scale.clock
  refine ⟨prepare E cs h code,fun π k => ⟨fair_enum scale.points scale.order,?_⟩⟩
  intro e P
  refine ⟨fun z _ hit => valid π P _ (e z) hit,?_⟩
  intro learn sat
  have estimate := probability π P _ h pr cap learn sat
  rw [Fintype.card_congr e]
  exact estimate.trans_eq (congrArg (fun t => 27 * t)
    (fair_count e (fun z => (both π P (leafExponent r s.n) z).isSome)).symm)

end Direct.Normal
