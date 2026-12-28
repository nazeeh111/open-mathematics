import Direct.CutBucket

/-!
# Conditional use of the same deterministic batch

The global comparison rank R pays for the measurements. A search that
succeeds at a smaller local rank r has the promised conditional error even
when the target has no rank-r representation on that face.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

variable {I J B L : Type} [Fintype I] [DecidableEq I]
  {s k e q R d l T : ℕ}

/-- Measurements on the original cube. Conditional probabilities are obtained
by multiplying both estimates and tolerances by two per pin. -/
def Boxes (W : Scores I) (v : Measure I) (f : Word I → Bool) (k q d : ℕ) :=
  ∀ P : Finset I, P.card ≤ d → ∀ z,
    (∀ b, Near (W (box P z) b) (k * err f (fun _ => b) (box P z)) q) ∧
    (∀ i, Near (v (box P z) i) (k * mass (box P z ∩ switched f i)) q)

section
variable [Fintype J] [DecidableEq B] [Fintype L]
  {base : J → Word B} {H : L → I → B}

theorem batch_on_faces (hd : d = 3*(R+l)) (ht : T = 32*d) (pd : 0 < d) (pq : 0 < q)
    (den : 32 * 2^d * 2^l * profile T R * q = k * space I)
    (maps : Separates H (profile T R + d)) (bias : CubeBias base s e)
    (unit : s * Fintype.card J = k * space I)
    (fine : 2 * ((profile T R)^2 * e) ≤ q)
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ R) :
    Boxes (labels H base s t.read) (edges H base s t.read) t.read k q d := by
  have tail := small_unknown hd ht pd pq den t fr cap
  have m := profile_pos T R
  have volume := pruned_size T R t cap
  have names := few_names T R t cap
  have pair := Nat.mul_le_mul_right e (Nat.pow_le_pow_left volume 2)
  have single : (prune T t).volume * e ≤ (profile T R)^2 * e := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (volume.trans (Nat.le_mul_of_pos_right _ m))
  intro P size z
  constructor
  · intro b
    exact (median_label maps bias unit t T P z b (by omega)).weaken (by omega)
  · intro i
    exact (median_edge maps bias unit t T P z i (by omega)).weaken (by omega)

theorem deterministic_faces [Nonempty J] [Nonempty L]
    (hd : d = 3*(R+l)) (ht : T = 32*d) (pd : 0 < d)
    (collisions : CollisionBound H (profile T R + d))
    (bias : ParityBias base (resolution d l (profile T R)) (Fintype.card J))
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ R) :
    let M := profile T R
    let s := resolution d l M * space I
    let k := resolution d l M * Fintype.card J
    let q := 2*M^2 * Fintype.card J * space I
    0 < k ∧ 32 * 2^d * 2^l * M * q = k * space I ∧
    Boxes (labels H base s t.read) (edges H base s t.read) t.read k q d := by
  have pm : 0 < profile T R := profile_pos T R
  have pj : 0 < Fintype.card J := Fintype.card_pos
  have pn : 0 < space I := Fintype.card_pos
  have maps := collisions_separate (by positivity) collisions
  have row := parity_to_cube (bias.scale (space I))
  refine ⟨by unfold resolution; positivity, by unfold resolution; ring, ?_⟩
  exact batch_on_faces hd ht pd (by positivity)
    (by unfold resolution; ring) maps row (by ring) (le_of_eq (by ring)) t fr cap

end

variable {f : Word I → Bool} {W : Scores I} {v : Measure I} {z : Word I}
    {P S G : Finset I} {a j w r : ℕ}

theorem Boxes.subtable (h : Boxes W v f k q d) (low : q ≤ a)
    (room : P.card + j ≤ d) (free : Disjoint P S) :
    accurate W f k a j S (box P z) := by
  induction j generalizing P S z with
  | zero => trivial
  | succ j ih =>
    rw [accurate]
    refine ⟨fun b => ((h P (by omega) z).1 b).weaken low,?_⟩
    intro i hi b
    have unused : i ∉ P := fun h => disjoint_left.mp free h hi
    have update : face (box P z) i b = box (insert i P) (Function.update z i b) := by
      rw [box,box,add_pin unused]
      ext x
      simp [face,fixOn,and_comm]
    rw [update]
    apply ih
    · rw [card_insert_of_not_mem unused]
      omega
    · apply disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp ha with same|mem
      · exact (mem_erase.mp hb).1 same
      · exact disjoint_left.mp free mem (mem_erase.mp hb).2

/-- Both measured and ideal scores are in joint count units. The factor
changing joint influence to conditional influence is common to all free bits. -/
theorem Boxes.prefix (h : Boxes W v f k q d) (size : P.card ≤ d) (included : G ⊆ S)
    {g : ℕ} (margin : 2*q < g)
    (order : separates (fun C i => k * mass (C ∩ switched f i)) (box P z) S G g) :
    separates v (box P z) S G 1 := by
  apply order_preserved order included _ margin
  intro i _
  have p := (h P size z).2 i
  exact ⟨p.2,p.1⟩

/-- Local tolerance at dyadic precision, in units of scaled true counts.
Rounding down cannot enlarge a stop's error. -/
def fee (k j w n : ℕ) := k*n/(4*2^j*2^w)

theorem affordable (pk : 0 < k)
    (den : 32 * 2^d * 2^l * profile T R * q = k * space I)
    (room : P.card + j ≤ d) (precision : w ≤ l) (z : Word I) :
    q ≤ fee k j w (mass (box P z)) ∧
    2^j * (3 * fee k j w (mass (box P z)) / k) ≤ mass (box P z) := by
  constructor
  · rw [fee,Nat.le_div_iff_mul_le (by positivity)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^P.card by positivity)
    have more : 4 * 2^(P.card+j) * 2^w ≤ 32 * 2^d * 2^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) room))
        (Nat.pow_le_pow_right (by decide) precision)
    calc
      _ = 4 * 2^(P.card+j) * 2^w * q := by rw [pow_add]; ring
      _ ≤ 32 * 2^d * 2^l * profile T R * q :=
        Nat.mul_le_mul_right q (more.trans (Nat.le_mul_of_pos_right _ (profile_pos T R)))
      _ = k * space I := den
      _ = _ := by rw [← cube_size P z]; ring
  · apply Nat.le_of_mul_le_mul_left _ pk
    let n := mass (box P z)
    let a := fee k j w n
    have one : 1 ≤ (2:ℕ)^w := Nat.one_le_pow _ _ (by decide)
    have low : 3 ≤ 4 * (2:ℕ)^w := by omega
    calc
      _ = 2^j * ((3*a/k)*k) := by dsimp only [a,n]; ring
      _ ≤ 2^j * (3*a) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 3 * (2^j*a) := by ring
      _ ≤ 4 * 2^w * (2^j*a) := Nat.mul_le_mul_right _ low
      _ = a * (4*2^j*2^w) := by ring
      _ ≤ k*n := Nat.div_mul_le_self _ _

/-- Soundness at a successful terminal, even if the target on that face
has rank above r. The terminal is an actual search return. -/
theorem Boxes.terminal (h : Boxes W v f k q d) (pk : 0 < k)
    (den : 32 * 2^d * 2^l * profile T R * q = k * space I)
    (depth : j = 3*(r+w)) (room : P.card + j ≤ d) (precision : w ≤ l)
    (free : Disjoint P S) {t : Budget.Tree I}
    (returned : search (decideLeaf W (fee k j w (mass (box P z)))) j S (box P z) r = some t) :
    good f (2^w) r j S (box P z) t := by
  obtain ⟨low,price⟩ := affordable pk den room precision z
  have valid := h.subtable (z := z) low room free
  have self : k * err f f Set.univ ≤ fee k j w (mass (box P z)) := by
    simp [err,mass,points]
  have flatness : flat S (box P z) := by
    intro x hx i hi b
    exact flat_box P z x hx i
      (mem_sdiff.mpr ⟨mem_univ _, fun hp => disjoint_left.mp free hp hi⟩) b
  exact accepted returned flatness (conditions pk self valid).2 (cutoff_nums depth) price

end Direct.Cut.Bucket
