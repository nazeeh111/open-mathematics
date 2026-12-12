import Barrier.Source
import Barrier.Moment

open Finset
open scoped BigOperators

namespace UniformBarrier.Game

variable {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Game V E Y)

def incident (v : V) := univ.filter fun e => G.u e = v ∨ G.v e = v

/-- max(1, ceil(N * degree(v) / m₀)), also at zero degree. -/
def copies (v : V) : ℕ :=
  (Fintype.card V * (G.incident v).card - 1) / Fintype.card E + 1

abbrev Clone := Σ v, Fin (G.copies v)
abbrev Choice := ∀ v, Fin (G.copies v)
abbrev Draw := E × G.Choice

omit [DecidableEq E] in
theorem copies_pos (v : V) : 0 < G.copies v := by
  exact Nat.succ_pos _

omit [DecidableEq E] in
theorem copies_bound (me : 0 < Fintype.card E) (v : V) :
    Fintype.card V * (G.incident v).card ≤ G.copies v * Fintype.card E ∧
    G.copies v * Fintype.card E ≤ Fintype.card V * (G.incident v).card + Fintype.card E := by
  let y := Fintype.card V * (G.incident v).card
  have lt := Nat.mod_lt (y-1) me
  have eq := Nat.mod_add_div (y-1) (Fintype.card E)
  change y ≤ ((y-1)/Fintype.card E + 1) * Fintype.card E ∧
    ((y-1)/Fintype.card E + 1) * Fintype.card E ≤ y + Fintype.card E
  rw [add_mul, one_mul, mul_comm ((y-1)/Fintype.card E)]
  omega

omit [DecidableEq E] in
theorem clone_count (me : 0 < Fintype.card E) :
    Fintype.card G.Clone ≤ 3 * Fintype.card V := by
  have cap : ∀ e ∈ (univ : Finset E),
      (univ.filter fun v => G.u e = v ∨ G.v e = v).card ≤ 2 := by
    intro e _
    refine le_trans (card_le_card (t := {G.u e, G.v e}) ?_) ((card_insert_le _ _).trans (by simp))
    intro v hv
    exact mem_insert.mpr ((mem_filter.mp hv).2.imp Eq.symm (fun h => mem_singleton.mpr h.symm))
  have deg : ∑ v, (G.incident v).card ≤ Fintype.card E * 2 := by
    simpa only [incident, card_univ] using
      total_degree univ univ (fun v e => G.u e = v ∨ G.v e = v) 2 cap
  have up := sum_le_sum (s := univ) (fun v _ => (G.copies_bound me v).2)
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at up
  simp only [Clone, Fintype.card_sigma, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ me
  linarith only [up, Nat.mul_le_mul_left (Fintype.card V) deg]

/-- One draw carries an original edge and one independently chosen copy
of every vertex. Only the two endpoint choices are used. -/
def pick (w : G.Draw) (v : V) : G.Clone := ⟨v, w.2 v⟩

def touch (z : G.Clone) : Finset G.Draw :=
  univ.filter fun w => w.1 ∈ G.incident z.1 ∧ w.2 z.1 = z.2

theorem touch_size (z : G.Clone) :
    (G.touch z).card * G.copies z.1 ≤ (G.incident z.1).card * Fintype.card G.Choice := by
  let source := G.touch z ×ˢ (univ : Finset (Fin (G.copies z.1)))
  let dest := G.incident z.1 ×ˢ (univ : Finset G.Choice)
  let f := fun w : G.Draw × Fin (G.copies z.1) =>
    (w.1.1, Function.update w.1.2 z.1 w.2)
  suffices h : source.card ≤ dest.card by simpa [source, dest] using h
  apply card_le_card_of_injOn f
  · exact fun w hw => mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hw).1).2.1, mem_univ _⟩
  rintro ⟨⟨e, x⟩, i⟩ hx ⟨⟨e', y⟩, j⟩ hy eq
  have he : e = e' := congrArg Prod.fst eq
  have hu : Function.update x z.1 i = Function.update y z.1 j := congrArg Prod.snd eq
  have hij : i = j := by simpa using congrFun hu z.1
  refine Prod.ext (Prod.ext he ?_) hij
  funext v
  by_cases ev : v = z.1
  · subst v
    exact (mem_filter.mp (mem_product.mp hx).1).2.2.trans
      (mem_filter.mp (mem_product.mp hy).1).2.2.symm
  simpa [Function.update_of_ne ev] using congrFun hu v

theorem touch_bound (me : 0 < Fintype.card E) (z : G.Clone) :
    (G.touch z).card * Fintype.card V ≤ Fintype.card G.Draw := by
  simp only [Draw, Fintype.card_prod]
  apply Nat.le_of_mul_le_mul_right _ (G.copies_pos z.1)
  linarith only [Nat.mul_le_mul_right (Fintype.card V) (G.touch_size z),
    Nat.mul_le_mul_right (Fintype.card G.Choice) (G.copies_bound me z.1).1]

variable {C : Type} [DecidableEq C] (group : G.Clone → C)

def seen (c : C) : Finset G.Draw :=
  univ.filter fun w => group (G.pick w (G.u w.1)) = c ∨ group (G.pick w (G.v w.1)) = c

theorem group_bound {h : ℕ} (me : 0 < Fintype.card E)
    (size : ∀ c, (univ.filter fun z => group z = c).card ≤ h) (c : C) :
    (G.seen group c).card * Fintype.card V ≤ Fintype.card G.Draw * h := by
  let S := univ.filter fun z => group z = c
  have sub : G.seen group c ⊆ S.biUnion G.touch := by
    intro w hw
    rcases (mem_filter.mp hw).2 with hu | hv
    · exact mem_biUnion.mpr ⟨G.pick w (G.u w.1), mem_filter.mpr ⟨mem_univ _, hu⟩,
        mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, rfl⟩⟩
    exact mem_biUnion.mpr ⟨G.pick w (G.v w.1), mem_filter.mpr ⟨mem_univ _, hv⟩,
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩, rfl⟩⟩
  have total := sum_le_sum (s := S) (fun z _ => G.touch_bound me z)
  rw [← sum_mul, sum_const, nsmul_eq_mul, Nat.cast_id] at total
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans (total.trans ?_)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (size c)

/-- Soundness threshold 1/(32 T²) before sampling. -/
def Tiny (T : ℕ) : Prop :=
  ∀ a : V → Y, (univ.filter fun e => G.accepts e (a (G.u e)) (a (G.v e))).card *
      (32*T^2) ≤ Fintype.card E

def wins (a : G.Clone → Y) : Finset G.Draw :=
  univ.filter fun w => G.accepts w.1 (a (G.pick w (G.u w.1))) (a (G.pick w (G.v w.1)))

omit [DecidableEq E] in
theorem win_bound {T : ℕ} (tiny : G.Tiny T) (a : G.Clone → Y) :
    (G.wins a).card * (32*T^2) ≤ Fintype.card G.Draw := by
  let score := fun (w : G.Choice) => (univ.filter fun e =>
    G.accepts e (a ⟨G.u e, w (G.u e)⟩) (a ⟨G.v e, w (G.v e)⟩)).card
  have eq : (G.wins a).card = ∑ w, score w := by
    simp only [wins, score, card_filter, pick]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [eq, Finset.sum_mul]
  have each : ∀ w, score w * (32*T^2) ≤ Fintype.card E := fun w => tiny (fun v => a ⟨v,w v⟩)
  simpa [Draw, Fintype.card_prod, mul_comm] using
    sum_le_sum (s := univ) (fun w _ => each w)

def sample {m : ℕ} (x : Fin m → G.Draw) : Game G.Clone (Fin m) Y where
  u i := G.pick (x i) (G.u (x i).1)
  v i := G.pick (x i) (G.v (x i).1)
  diff i eq := G.diff (x i).1 (congrArg Sigma.fst eq)
  accepts i := G.accepts (x i).1

omit [DecidableEq E] in
theorem sample_solved {m : ℕ} (x : Fin m → G.Draw) (h : G.Solved) :
    (G.sample x).Solved := by
  obtain ⟨a, ha⟩ := h
  exact ⟨fun z => a z.1, fun i => ha (x i).1⟩


open UniformBarrier.Sampling

variable [Fintype C]

/-- Except on at most a 1/24 fraction of the draw vectors, every group
has the required incidence cap. Here the sampling constant is 4*t. -/

theorem loads_good {m h t : ℕ} (nv : 0 < Fintype.card V) (me : 0 < Fintype.card E)
    (size : ∀ c, (univ.filter fun z => group z = c).card ≤ h)
    (sample_size : m = Fintype.card V*4*t) (count : 24*Fintype.card C ≤ 2^(h*t)) :
    ∃ bad : Finset (Fin m → G.Draw), 24 * bad.card ≤ Fintype.card (Fin m → G.Draw) ∧
      ∀ x ∉ bad, ∀ c, ((G.sample x).agenda group c).card ≤ 16*t*h := by
  let fail := fun c => univ.filter fun x : Fin m → G.Draw => 16*t*h < Sampling.hits (G.seen group c) x
  refine ⟨univ.biUnion fail, Sampling.many (G.seen group) fail nv (G.group_bound group me size)
    sample_size ?_ count, ?_⟩
  · intro c x hx
    have huge : 16*t*h < Sampling.hits (G.seen group c) x := (mem_filter.mp hx).2
    linarith only [huge, Nat.zero_le (h*t)]
  intro x hx c
  have eq : ((G.sample x).agenda group c).card = Sampling.hits (G.seen group c) x := by
    simp [sample, agenda, seen, Sampling.hits]
  rw [eq]
  exact Nat.le_of_not_gt (fun hbad => hx (mem_biUnion.mpr
    ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩))

variable [Fintype Y] [Nonempty Y]

theorem values_good {m T u : ℕ} (ht : 0 < T) (me : 0 < Fintype.card E)
    (sample_size : m = (32*T^2)*4*u)
    (count : 24*(Fintype.card Y)^(3*Fintype.card V) ≤ 2^u) :
    ∃ bad : Finset (Fin m → G.Draw), 24 * bad.card ≤ Fintype.card (Fin m → G.Draw) ∧
      ∀ x ∉ bad, G.Tiny T → (G.sample x).Low T := by
  by_cases low : G.Tiny T
  case neg => exact ⟨∅, by simp, fun _ _ h => (low h).elim⟩
  let fail := fun a => univ.filter fun x : Fin m → G.Draw =>
    m < Sampling.hits (G.wins a) x * T^2 * 16
  have ct : 24 * Fintype.card (G.Clone → Y) ≤ 2^(1*u) := by
    rw [Fintype.card_fun, one_mul]
    exact (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_right Fintype.card_pos (G.clone_count me))).trans count
  have hp : 0 < 32*T^2 := Nat.mul_pos (by decide) (Nat.pow_pos ht)
  refine ⟨univ.biUnion fail, Sampling.many G.wins fail hp (fun a => by simpa using G.win_bound low a)
    sample_size ?_ ct, ?_⟩
  · intro a x hx
    have hb : m < Sampling.hits (G.wins a) x * T^2 * 16 := (mem_filter.mp hx).2
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ht (n := 2))
    linarith only [sample_size, hb]
  intro x hx _ a
  have safe : Sampling.hits (G.wins a) x * T^2 * 16 ≤ m := Nat.le_of_not_gt (fun hbad =>
    hx (mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩))
  simpa [sample, wins, Sampling.hits] using safe

omit [Fintype Y] [Nonempty Y] [DecidableEq E] in
theorem draw_pos (me : 0 < Fintype.card E) : 0 < Fintype.card G.Draw := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp me
  exact Fintype.card_pos_iff.mpr ⟨e, fun v => ⟨0, G.copies_pos v⟩⟩

/-- Ideal draws. All good samples inherit satisfiability, and in the
low-value case all good samples have value at most 1/(16 T²). The same
event also enforces the incidence cap. -/
theorem sample_good {m h T t u : ℕ} (ht : 0 < T) (nv : 0 < Fintype.card V)
    (me : 0 < Fintype.card E)
    (size : ∀ c, (univ.filter fun z => group z = c).card ≤ h)
    (loads : m = Fintype.card V*4*t) (values : m = (32*T^2)*4*u)
    (gc : 24*Fintype.card C ≤ 2^(h*t))
    (vc : 24*(Fintype.card Y)^(3*Fintype.card V) ≤ 2^u) :
    ∃ bad : Finset (Fin m → G.Draw), 12 * bad.card ≤ Fintype.card (Fin m → G.Draw) ∧
      ∀ x ∉ bad,
        (∀ c, ((G.sample x).agenda group c).card ≤ 16*t*h) ∧
        (G.Solved → (G.sample x).Solved) ∧ (G.Tiny T → (G.sample x).Low T) := by
  obtain ⟨S,hS,hg⟩ := G.loads_good group nv me size loads gc
  obtain ⟨U,hU,hv⟩ := G.values_good ht me values vc
  refine ⟨S ∪ U, ?_, ?_⟩
  · linarith only [hS, hU, card_union_le S U]
  intro x hx
  exact ⟨hg x (fun h => hx (mem_union_left _ h)), G.sample_solved x,
    hv x (fun h => hx (mem_union_right _ h))⟩

end UniformBarrier.Game
