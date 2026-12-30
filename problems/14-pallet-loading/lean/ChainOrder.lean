import Init

/-! Numerical budgets for a chain of grids.

For one axis the signed moves are s₁,…,sₗ and the endpoint counts are
v₀,…,vₗ. Both sᵢ + k vᵢ₋₁ and sᵢ + k vᵢ must be nonnegative. The other
axis has the same constraints with the tile sides exchanged.
-/
namespace PalletLoading.ChainOrder

def peak : List Nat → Nat
  | [] => 0
  | p :: ps => max p (peak ps)

/-- Starting with t = 0 pads the list by zero at both ends and takes
each adjacent maximum. -/
def adjacent (t : Nat) : List Nat → List Nat
  | [] => [t]
  | p :: ps => max t p :: adjacent p ps

/-- Each p is a lower bound on both adjacent endpoints. -/
def Covers : List Nat → List Nat → Prop
  | [], [_] => True
  | p :: ps, x :: y :: ys => p ≤ x ∧ p ≤ y ∧ Covers ps (y :: ys)
  | _, _ => False

theorem adjacent_lower (ps : List Nat) (t : Nat) :
    ps.sum + max t (peak ps) ≤ (adjacent t ps).sum := by
  induction ps generalizing t with
  | nil => simp [peak, adjacent]
  | cons p ps ih =>
    simp only [peak, adjacent, List.sum_cons]
    have := ih p
    omega

theorem adjacent_le {ps vs : List Nat} {t x : Nat}
    (h : Covers ps (x :: vs)) (ht : t ≤ x) :
    (adjacent t ps).sum ≤ (x :: vs).sum := by
  induction ps generalizing t x vs with
  | nil =>
    cases vs with
    | nil => simpa [adjacent] using ht
    | cons => contradiction
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx, hy, rest⟩ := h
      exact Nat.add_le_add (Nat.max_le.mpr ⟨ht, hx⟩) (ih rest hy)

/-- Any order pays at least the sum of charges plus the largest charge. -/
theorem covers_lower {ps vs : List Nat} (h : Covers ps vs) :
    ps.sum + peak ps ≤ vs.sum := by
  cases vs with
  | nil => cases ps <;> contradiction
  | cons x xs =>
    have lo := adjacent_lower ps 0
    have hi := adjacent_le h (Nat.zero_le x)
    omega

private theorem peak_le {p : Nat} {ps : List Nat} (h : ∀ q ∈ ps, q ≤ p) :
    peak ps ≤ p := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    exact Nat.max_le.mpr ⟨h q (by simp), ih (fun r hr => h r (by simp [hr]))⟩

/-- The first endpoint receives the entire surplus on a decreasing axis. -/
theorem covers_desc {ps : List Nat} {m : Nat} (ord : ps.Pairwise (· ≥ ·))
    (hm : peak ps ≤ m) : Covers ps (m :: ps) := by
  induction ps generalizing m with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hm, Nat.le_refl _, ih tail (peak_le head)⟩

/-- The last endpoint receives the entire surplus on an increasing axis. -/
theorem covers_asc {ps : List Nat} {m : Nat} (ord : ps.Pairwise (· ≤ ·))
    (hm : peak ps ≤ m) : Covers ps (ps ++ [m]) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
    rw [peak] at hm
    have rest := ih tail (Nat.le_trans (Nat.le_max_right _ _) hm)
    cases ps with
    | nil => exact ⟨Nat.le_refl _, Nat.le_trans (Nat.le_max_left _ _) hm, rest⟩
    | cons q qs => exact ⟨Nat.le_refl _, head q (by simp), rest⟩

def charge (k : Nat) (s : Int) : Nat := (-(s / (k : Int))).toNat

def adjusted (k : Nat) (s : Int) : Int := s + (k : Int) * charge k s

theorem charge_le {k : Nat} (hk : 0 < k) (s : Int) (x : Nat) :
    charge k s ≤ x ↔ 0 ≤ s + (k : Int) * x := by
  have h := Int.le_ediv_iff_mul_le (a := -(x : Int)) (b := s) (c := k) (by omega)
  rw [Int.neg_mul, Int.mul_comm (x : Int)] at h
  unfold charge
  omega

theorem adjusted_nonneg {k : Nat} (hk : 0 < k) (s : Int) : 0 ≤ adjusted k s :=
  (charge_le hk s _).mp (Nat.le_refl _)

/-- Direct checks on the two increments at each step, before charging. -/
def Advances (k : Nat) : List Int → List Nat → Prop
  | [], [_] => True
  | s :: ss, x :: y :: ys =>
    0 ≤ s + (k : Int) * x ∧ 0 ≤ s + (k : Int) * y ∧ Advances k ss (y :: ys)
  | _, _ => False

theorem advances_iff {k : Nat} (hk : 0 < k) (ss : List Int) (vs : List Nat) :
    Advances k ss vs ↔ Covers (ss.map (charge k)) vs := by
  induction ss generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons x xs => cases xs <;> rfl
  | cons s ss ih =>
    cases vs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => simp only [Advances, List.map_cons, Covers, ih, charge_le hk]

/-- The signed increments and all endpoint counts give the wall total. -/
def Feasible (k R : Nat) (ss : List Int) : Prop :=
  ∃ vs : List Nat, Advances k ss vs ∧ (R : Int) = ss.sum + (k : Int) * vs.sum

/-- The leftover is a multiple of k with quotient at least the peak. -/
def Budget (k R : Nat) (ss : List Int) : Prop :=
  ∃ m : Nat, peak (ss.map (charge k)) ≤ m ∧
    (R : Int) = (ss.map (adjusted k)).sum + (k : Int) * m

private theorem wall_eq (k : Nat) (ss : List Int) (m : Nat) :
    (ss.map (adjusted k)).sum + (k : Int) * m =
      ss.sum + (k : Int) * ((ss.map (charge k)).sum + m : Nat) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons, adjusted, Nat.add_assoc,
      Int.natCast_add, Int.mul_add] at ih ⊢
    omega

theorem necessary {k R : Nat} {ss : List Int} (hk : 0 < k)
    (h : Feasible k R ss) : Budget k R ss := by
  obtain ⟨vs, steps, eq⟩ := h
  have bound := covers_lower ((advances_iff hk ss vs).mp steps)
  refine ⟨vs.sum - (ss.map (charge k)).sum, by omega, ?_⟩
  rw [wall_eq, Nat.add_sub_of_le (by omega), eq]

private theorem sum_final (ps : List Nat) (m : Nat) : (ps ++ [m]).sum = ps.sum + m := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih, Nat.add_assoc]

theorem adjacent_exact {ps : List Nat}
    (ord : ps.Pairwise (· ≥ ·) ∨ ps.Pairwise (· ≤ ·)) :
    (adjacent 0 ps).sum = ps.sum + peak ps := by
  have lo := adjacent_lower ps 0
  cases ord with
  | inl desc =>
    have hi := adjacent_le (covers_desc desc (Nat.le_refl _)) (Nat.zero_le _)
    rw [List.sum_cons] at hi
    omega
  | inr asc =>
    cases ps with
    | nil => simp [adjacent, peak]
    | cons p ps =>
      have hi : (adjacent 0 (p :: ps)).sum ≤ ((p :: ps) ++ [peak (p :: ps)]).sum :=
        adjacent_le (x := p) (vs := ps ++ [peak (p :: ps)])
          (covers_asc asc (Nat.le_refl _)) (Nat.zero_le _)
      rw [sum_final] at hi
      omega

theorem sufficient {k R : Nat} {ss : List Int} (hk : 0 < k)
    (ord : (ss.map (charge k)).Pairwise (· ≥ ·) ∨ (ss.map (charge k)).Pairwise (· ≤ ·))
    (h : Budget k R ss) : Feasible k R ss := by
  obtain ⟨m, hm, eq⟩ := h
  rw [wall_eq] at eq
  cases ord with
  | inl desc =>
    refine ⟨_, (advances_iff hk ss _).mpr (covers_desc desc hm), ?_⟩
    rwa [List.sum_cons, Nat.add_comm m]
  | inr asc =>
    refine ⟨_, (advances_iff hk ss _).mpr (covers_asc asc hm), ?_⟩
    rwa [sum_final]

/-! Paired moves. The sign of the rectangular gap rules out a simultaneous
positive charge on both axes. Thus one lexicographic sort suffices. -/

abbrev Move := Int × Int

def Sign (a b f d : Nat) (s : Move) : Prop :=
  0 ≤ ((a : Int) * s.1 - ↑(f * b)) * (↑(d * a) - (b : Int) * s.2)

variable {a b f d R T : Nat} {xs ys : List Move}

private theorem charge_zero {k : Nat} (hk : 0 < k) {s : Int} (h : 0 ≤ s) :
    charge k s = 0 :=
  Nat.eq_zero_of_le_zero ((charge_le hk s 0).mpr (by simpa using h))

theorem disjoint {s : Move} (ha : 0 < a) (hb : 0 < b) (h : Sign a b f d s) :
    charge b s.1 = 0 ∨ charge a s.2 = 0 := by
  by_cases hx : 0 ≤ s.1
  · exact Or.inl (charge_zero hb hx)
  by_cases hy : 0 ≤ s.2
  · exact Or.inr (charge_zero ha hy)
  have x := Int.mul_neg_of_pos_of_neg (show 0 < (a : Int) by omega) (Int.not_le.mp hx)
  have y := Int.mul_neg_of_pos_of_neg (show 0 < (b : Int) by omega) (Int.not_le.mp hy)
  unfold Sign at h
  exact False.elim (Int.not_le_of_gt (Int.mul_neg_of_neg_of_pos (by omega) (by omega)) h)

def Ordered (a b : Nat) (xs : List Move) : Prop :=
  ((xs.map Prod.fst).map (charge b)).Pairwise (· ≥ ·) ∧
  ((xs.map Prod.snd).map (charge a)).Pairwise (· ≤ ·)

def before (a b : Nat) (x y : Move) : Bool :=
  decide (charge b x.1 > charge b y.1 ∨
    charge b x.1 = charge b y.1 ∧ charge a x.2 ≤ charge a y.2)

def canonical (a b : Nat) (xs : List Move) : List Move := xs.mergeSort (before a b)

theorem canonical_perm (a b : Nat) (xs : List Move) : (canonical a b xs).Perm xs :=
  List.mergeSort_perm _ _

theorem canonical_order (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ xs, Sign a b f d x) :
    Ordered a b (canonical a b xs) := by
  have sorted : (canonical a b xs).Pairwise (fun x y => before a b x y = true) := by
    apply List.sorted_mergeSort
    · intro x y z
      simp [before]
      omega
    · intro x y
      simp [before]
      omega
  simp only [Ordered, List.pairwise_map]
  constructor
  · apply sorted.imp
    intro x y xy
    simp [before] at xy
    omega
  · apply sorted.imp_of_mem
    intro x y hx _ xy
    have dx := disjoint ha hb (h x ((canonical_perm a b xs).mem_iff.mp hx))
    simp [before] at xy
    omega

private theorem budget_perm {ss ts : List Int} (k B : Nat) (p : ss.Perm ts) :
    Budget k B ss ↔ Budget k B ts := by
  have same : peak (ss.map (charge k)) = peak (ts.map (charge k)) ∧
      (ss.map (adjusted k)).sum = (ts.map (adjusted k)).sum := by
    induction p with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ ih => simp [peak, ih.1, ih.2]
    | swap => simp only [List.map_cons, peak, List.sum_cons]; omega
    | trans _ _ u v => exact ⟨u.1.trans v.1, u.2.trans v.2⟩
  unfold Budget
  rw [same.1, same.2]

def Realizable (a b R T : Nat) (xs : List Move) : Prop :=
  Feasible b R (xs.map Prod.fst) ∧ Feasible a T (xs.map Prod.snd)

def Budgets (a b R T : Nat) (xs : List Move) : Prop :=
  Budget b R (xs.map Prod.fst) ∧ Budget a T (xs.map Prod.snd)

theorem budgets_perm (p : ys.Perm xs) : Budgets a b R T ys ↔ Budgets a b R T xs :=
  and_congr (budget_perm b R (p.map Prod.fst)) (budget_perm a T (p.map Prod.snd))

theorem sorted_iff (ha : 0 < a) (hb : 0 < b) (ord : Ordered a b xs) :
    Realizable a b R T xs ↔ Budgets a b R T xs :=
  ⟨fun h => ⟨necessary hb h.1, necessary ha h.2⟩,
   fun h => ⟨sufficient hb (Or.inl ord.1) h.1, sufficient ha (Or.inr ord.2) h.2⟩⟩

/-- The budgets can be checked before sorting and realized in canonical order. -/
theorem canonical_iff (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ xs, Sign a b f d x) :
    Realizable a b R T (canonical a b xs) ↔ Budgets a b R T xs :=
  (sorted_iff ha hb (canonical_order ha hb h)).trans (budgets_perm (canonical_perm a b xs))

theorem exists_order_iff (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ xs, Sign a b f d x) :
    (∃ ys, ys.Perm xs ∧ Realizable a b R T ys) ↔ Budgets a b R T xs := by
  constructor
  · rintro ⟨ys, p, hx, hy⟩
    exact (budgets_perm p).mp ⟨necessary hb hx, necessary ha hy⟩
  · exact fun u => ⟨_, canonical_perm a b xs, (canonical_iff ha hb h).mpr u⟩

/-! Reconstruct the coordinates. In units of a, write pᵢ = a lᵢ and
qᵢ = f b + a rᵢ. Then rᵢ = lᵢ + b vᵢ and lᵢ₊₁ = rᵢ + sᵢ₊₁.
The second axis uses the same calculation with a and b exchanged. -/

private structure Trace (k p R : Nat) (ss : List Int) where
  l : Nat → Nat
  r : Nat → Nat
  first : l 0 = p
  last : r ss.length = R
  step : ∀ i (hi : i < ss.length), l i ≤ l (i+1) ∧ r i ≤ r (i+1) ∧
    (l (i+1) : Int) = (r i : Int) + ss[i]
  span : ∀ i, ∃ v : Nat, r i = l i + k*v

private theorem trace_of_advances {k : Nat} (ss : List Int) (p x : Nat) (vs : List Nat)
    (h : Advances k ss (x :: vs))
    (eq : (R : Int) = (p : Int) + ss.sum + (k : Int) * (x :: vs).sum) :
    ∃ t : Trace k p R ss, t.r 0 = p + k*x := by
  induction ss generalizing p x vs with
  | nil =>
    cases vs with
    | cons => contradiction
    | nil =>
      refine ⟨⟨fun _ => p, fun _ => p + k*x, rfl, ?_, ?_, fun _ => ⟨x, rfl⟩⟩, rfl⟩
      · apply Int.ofNat_inj.mp
        simpa using eq.symm
      · simp
  | cons s ss ih =>
    cases vs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx, hy, steps⟩ := h
      let u := ((↑(p + k*x) : Int) + s).toNat
      have hu : (u : Int) = ↑(p + k*x) + s := by
        apply Int.toNat_of_nonneg
        rw [Int.natCast_add, Int.natCast_mul]
        omega
      have rest : (R : Int) = (u : Int) + ss.sum + (k : Int) * (y :: ys).sum := by
        rw [hu, Int.natCast_add, Int.natCast_mul]
        rw [List.sum_cons, List.sum_cons, Int.natCast_add, Int.mul_add] at eq
        omega
      obtain ⟨t, ht⟩ := ih u y ys steps rest
      let l : Nat → Nat := fun | 0 => p | i+1 => t.l i
      let r : Nat → Nat := fun | 0 => p + k*x | i+1 => t.r i
      refine ⟨⟨l, r, rfl, t.last, ?_, ?_⟩, rfl⟩
      · intro i hi
        cases i with
        | zero =>
          change p ≤ t.l 0 ∧ p + k*x ≤ t.r 0 ∧ (t.l 0 : Int) = ↑(p + k*x) + s
          rw [t.first, ht]
          refine ⟨Int.ofNat_le.mp ?_, Int.ofNat_le.mp ?_, hu⟩
          all_goals
            simp only [Int.natCast_add, Int.natCast_mul] at hu ⊢
            omega
        | succ i => exact t.step i (Nat.lt_of_succ_lt_succ hi)
      · intro i
        cases i with
        | zero => exact ⟨x, rfl⟩
        | succ i => exact t.span i

private theorem increasing {g : Nat → Nat} {i j n : Nat}
    (step : ∀ t, t < n → g t ≤ g (t+1)) (ij : i ≤ j) (jn : j ≤ n) : g i ≤ g j := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · exact Nat.le_trans (ih h (by omega)) (step j (by omega))
    · rw [show i = j+1 by omega]
      exact Nat.le_refl _

/-- Actual coordinates on one axis, indexed from the initial vertex to
the terminal vertex. Each signed gap is measured from qᵢ to pᵢ₊₁. -/
structure Axis (a b f R : Nat) (xs : List Move) (key : Move → Int) where
  p : Fin (xs.length+1) → Nat
  q : Fin (xs.length+1) → Nat
  first : p 0 = 0
  last : q (Fin.last xs.length) = f*b + a*R
  pm : ∀ ⦃i j⦄, i ≤ j → p i ≤ p j
  qm : ∀ ⦃i j⦄, i ≤ j → q i ≤ q j
  pq : ∀ i, p i ≤ q i
  left : ∀ i, a ∣ p i
  right : ∀ i, a ∣ f*b + a*R - q i
  middle : ∀ i, b ∣ q i - p i
  gap : ∀ i : Fin xs.length,
    (p i.succ : Int) - q i.castSucc = (a : Int) * key xs[i.val] - ↑(f*b)

theorem axis_of_feasible {key : Move → Int} (h : Feasible b R (xs.map key)) :
    Nonempty (Axis a b f R xs key) := by
  obtain ⟨vs, steps, eq⟩ := h
  cases vs with
  | nil => cases xs <;> simp [Advances] at steps
  | cons x vs =>
    obtain ⟨t, _⟩ := trace_of_advances (R := R) (xs.map key) 0 x vs steps (by simpa using eq)
    have edge (i : Nat) (hi : i < xs.length) :
        t.l i ≤ t.l (i+1) ∧ t.r i ≤ t.r (i+1) ∧
        (t.l (i+1) : Int) = (t.r i : Int) + key xs[i] := by
      have hi' : i < (xs.map key).length := by simpa using hi
      obtain ⟨hl, hr, e⟩ := t.step i hi'
      exact ⟨hl, hr, e.trans (congrArg ((t.r i : Int) + ·)
        (List.getElem_map key (l := xs) (h := hi')))⟩
    have span (i : Nat) :
        a*t.l i ≤ f*b + a*t.r i ∧ b ∣ f*b + a*t.r i - a*t.l i := by
      obtain ⟨v, hv⟩ := t.span i
      have e : f*b + a*t.r i = a*t.l i + b*(f+a*v) := by
        rw [hv, Nat.mul_add, Nat.mul_add b f, Nat.mul_comm f b,
          Nat.mul_left_comm a b, Nat.add_left_comm]
      rw [e]
      exact ⟨Nat.le_add_right _ _, ⟨f+a*v, Nat.add_sub_cancel_left ..⟩⟩
    refine ⟨⟨fun i => a*t.l i.val, fun i => f*b + a*t.r i.val, ?_, ?_, ?_, ?_,
      fun i => (span i.val).1, fun i => ⟨t.l i.val, rfl⟩, ?_, fun i => (span i.val).2, ?_⟩⟩
    · change a*t.l 0 = 0
      rw [t.first, Nat.mul_zero]
    · change f*b + a*t.r xs.length = _
      have last := t.last
      rw [List.length_map] at last
      rw [last]
    · intro i j hij
      exact Nat.mul_le_mul_left a (increasing (g := t.l) (n := xs.length)
        (fun r hr => (edge r hr).1) hij (Nat.le_of_lt_succ j.isLt))
    · intro i j hij
      exact Nat.add_le_add_left (Nat.mul_le_mul_left a (increasing (g := t.r) (n := xs.length)
        (fun r hr => (edge r hr).2.1) hij (Nat.le_of_lt_succ j.isLt))) _
    · intro i
      exact ⟨R - t.r i.val, by rw [Nat.add_sub_add_left, Nat.mul_sub]⟩
    · intro i
      change (↑(a*t.l (i.val+1)) : Int) - ↑(f*b + a*t.r i.val) = _
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul a, (edge _ i.isLt).2.2, Int.mul_add]
      omega

private theorem sign_pair {p q z w : Nat} {X Y : Int}
    (h : 0 ≤ X * Y) (hx : (p : Int) - q = X) (hy : (z : Int) - w = -Y) :
    (q ≤ p ∧ z ≤ w) ∨ (p ≤ q ∧ w ≤ z) := by
  have u : ¬ (0 < X ∧ Y < 0) := fun t => Int.not_le_of_gt (Int.mul_neg_of_pos_of_neg t.1 t.2) h
  have v : ¬ (X < 0 ∧ 0 < Y) := fun t => Int.not_le_of_gt (Int.mul_neg_of_neg_of_pos t.1 t.2) h
  omega

/-- The four arrays are x.p, x.q, y.p and y.q. The last two are z and w
in the vertical direction, with w indexed from zero. -/
structure Endpoints (a b f d R T : Nat) (xs : List Move) where
  x : Axis a b f R xs Prod.fst
  y : Axis b a d T xs Prod.snd
  sign : ∀ i : Fin xs.length,
    (x.q i.castSucc ≤ x.p i.succ ∧ y.p i.succ ≤ y.q i.castSucc) ∨
    (x.p i.succ ≤ x.q i.castSucc ∧ y.q i.castSucc ≤ y.p i.succ)

theorem coordinates (h : ∀ x ∈ xs, Sign a b f d x) (ok : Realizable a b R T xs) :
    Nonempty (Endpoints a b f d R T xs) := by
  obtain ⟨x⟩ := axis_of_feasible (a := a) (f := f) ok.1
  obtain ⟨y⟩ := axis_of_feasible (a := b) (f := d) ok.2
  refine ⟨⟨x, y, ?_⟩⟩
  intro i
  have s := h _ (List.getElem_mem (l := xs) i.isLt)
  unfold Sign at s
  refine sign_pair s (x.gap i) ?_
  rw [y.gap]
  omega

/-- From the two unsorted budgets to simultaneous coordinates, with exact
signed gap lengths and divisibilities at every vertex. -/
theorem canonical_coordinates (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ xs, Sign a b f d x)
    (cost : Budgets a b R T xs) : Nonempty (Endpoints a b f d R T (canonical a b xs)) :=
  coordinates (fun x hx => h x ((canonical_perm a b xs).mem_iff.mp hx))
    ((canonical_iff ha hb h).mpr cost)

#print axioms adjacent_lower
#print axioms adjacent_exact
#print axioms covers_lower
#print axioms necessary
#print axioms sufficient
#print axioms sorted_iff
#print axioms canonical_iff
#print axioms exists_order_iff
#print axioms coordinates
#print axioms canonical_coordinates

end PalletLoading.ChainOrder
