import Std

/-!
# A signed sum with two prescribed incidences

Integer coefficients for the argument with one distinguished digon. The variables
`a,b` in a free circuit list the spoke weights at the heads in the two senses.
The argument uses only the coefficients through the first possibly nonzero one.
-/
namespace PairBalance

abbrev Series := Nat → Int

/-- Multiply a series by 1 + t z. -/
def step (t : Int) (f : Series) : Series
  | 0 => f 0
  | n + 1 => f (n + 1) + t * f n

def act : List Int → Series → Series
  | [], f => f
  | t :: ts, f => step t (act ts f)

def Vanish (f : Series) (m : Nat) : Prop := ∀ i, i < m → f i = 0

theorem leading (xs : List Int) {f : Series} {m : Nat} (hf : Vanish f m) :
    Vanish (act xs f) m ∧ act xs f m = f m ∧
    act xs f (m + 1) = f (m + 1) + xs.sum * f m := by
  induction xs with
  | nil => simp [act, hf]
  | cons t ts ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have hh (i : Nat) (hi : i ≤ m) : step t (act ts f) i = act ts f i := by
      cases i with
      | zero => rfl
      | succ i => simp [step, h0 i (by omega)]
    constructor
    · intro i hi
      exact (hh i (by omega)).trans (h0 i hi)
    constructor
    · exact (hh m (by omega)).trans h1
    · simp only [act, step, h2, h1, List.sum_cons, Int.add_mul]
      omega

structure Circuit where
  winding : Bool
  a : List Int
  b : List Int
  positive : winding = false → b.sum < a.sum

def order : List Circuit → Nat
  | [] => 0
  | c :: cs => if c.winding then order cs else order cs + 1

/-- The two free orientations have the same sign for a winding circuit
and opposite signs for an ordinary circuit. -/
def orbit (g : Int → Int) : List Circuit → Int → Series
  | [], w => fun i => if i = 0 then g w else 0
  | c :: cs, w =>
    if c.winding then
      fun i => act c.a (orbit g cs (w+1)) i + act c.b (orbit g cs (w-1)) i
    else
      fun i => act c.a (orbit g cs w) i - act c.b (orbit g cs w) i

def LinearWeight (g : Int → Int) : Prop := ∀ w, g (w+1) + g (w-1) = 2 * g w

theorem orbit_leading {g : Int → Int} (hg : LinearWeight g) (cs : List Circuit) :
    ∃ a : Int, 0 < a ∧ ∀ w, Vanish (orbit g cs w) (order cs) ∧
      orbit g cs w (order cs) = a * g w := by
  induction cs with
  | nil =>
    refine ⟨1, by decide, fun w => ?_⟩
    simp [orbit, order, Vanish]
  | cons c cs ih =>
    obtain ⟨a,ha,h⟩ := ih
    cases hc : c.winding with
    | true =>
      refine ⟨a*2, by omega, fun w => ?_⟩
      obtain ⟨za,va,_⟩ := leading c.a (h (w+1)).1
      obtain ⟨zb,vb,_⟩ := leading c.b (h (w-1)).1
      simp only [order, orbit, hc, if_true]
      constructor
      · intro i hi
        dsimp only
        rw [za i hi, zb i hi]; rfl
      · rw [va, vb, (h (w+1)).2, (h (w-1)).2, ← Int.mul_add, hg w, Int.mul_assoc]
    | false =>
      refine ⟨(c.a.sum - c.b.sum) * a, Int.mul_pos (by have := c.positive hc; omega) ha,
        fun w => ?_⟩
      obtain ⟨za,va,na⟩ := leading c.a (h w).1
      obtain ⟨zb,vb,nb⟩ := leading c.b (h w).1
      simp only [order, orbit, hc, Bool.false_eq_true, if_false]
      constructor
      · intro i hi
        dsimp only
        by_cases he : i = order cs
        · rw [he, va, vb]; omega
        · rw [za i (by omega), zb i (by omega)]; rfl
      · rw [na, nb, (h w).2, Int.mul_assoc, Int.sub_mul]
        omega

/-- A reflection makes the first pinned sense counterclockwise.
The parity argument takes place at a common minimum degree m. -/
def weight (same : Bool) (k m : Nat) (w : Int) : Int :=
  if (k+m)%2 = 0 then (if same then 2*w-1 else 1)
  else (if same then 1 else -w)

theorem weight_linear (same : Bool) (k m : Nat) : LinearWeight (weight same k m) := by
  intro w
  cases same <;> by_cases h : (k+m)%2 = 0 <;> simp [weight, h] <;> omega

/-- q fixed odd circuits, u of them clockwise and total fixed winding w.
At most one fixed circuit surrounds the digon. -/
def PinData (same : Bool) (q u : Nat) (w : Int) : Prop :=
  if same then u = 0 ∧ ((q = 0 ∧ w = 1) ∨
    (q = 1 ∧ (w = 0 ∨ w = 1)) ∨ (q = 2 ∧ w = 0))
  else (q = 2 ∧ u = 1 ∧ w = 0) ∨
       (q = 1 ∧ u = 0 ∧ w = -1) ∨ (q = 1 ∧ u = 1 ∧ w = 1)

def sign (n : Nat) (x : Int) : Int := if n%2 = 0 then x else -x

theorem sign_add (x y : Nat) (a : Int) : sign x (sign y a) = sign (x+y) a := by
  unfold sign
  split <;> split <;> split <;> omega

/-- k is the sum of circuit lengths, m counts free odd circuits, d all
even circuits, v the clockwise even ones and b all negative arrows. -/
theorem common_sign {same : Bool} {k m q u d v b : Nat} {w : Int}
    (h : PinData same q u w)
    (hb : 2*b + 6*u + 4*v = k + 3*(m+q) + 2*d) (a : Int) :
    sign ((k+m+1)/2) (sign (m+q+d) (sign b (a * weight same k m w))) = a := by
  rw [sign_add, sign_add]
  have law : weight same k m w = sign ((k+m+1)/2 + (m+q+d) + b) 1 := by
    cases same <;> simp [PinData] at h <;> simp [weight,sign] <;> split <;> split <;> omega
  rw [law]
  unfold sign
  split <;> simp [Int.mul_neg]

structure Block (same : Bool) (k : Nat) where
  free : List Circuit
  fixed : List Int
  q : Nat
  u : Nat
  d : Nat
  v : Nat
  b : Nat
  w : Int
  pins : PinData same q u w
  balance : 2*b + 6*u + 4*v = k + 3*(order free+q) + 2*d

variable {same : Bool} {k : Nat}

def Block.coeff (r : Block same k) (m : Nat) : Int :=
  sign (order r.free + r.q + r.d) (sign r.b
    (act r.fixed (orbit (weight same k m) r.free r.w) m))

theorem coeff_min (r : Block same k) (m : Nat) (hm : m ≤ order r.free) :
    0 ≤ sign ((k+m+1)/2) (r.coeff m) ∧
    (m = order r.free → 0 < sign ((k+m+1)/2) (r.coeff m)) := by
  obtain ⟨a,ha,h⟩ := orbit_leading (weight_linear same k m) r.free
  obtain ⟨hz,hl,_⟩ := leading r.fixed (h r.w).1
  by_cases he : m = order r.free
  · subst m
    unfold Block.coeff
    rw [hl, (h r.w).2, common_sign r.pins r.balance]
    exact ⟨Int.le_of_lt ha, fun _ => ha⟩
  · have hz' := hz m (by omega)
    simp [Block.coeff, hz', he, sign]

theorem signed_add (i : Nat) (a b : Int) : sign i (a+b) = sign i a + sign i b := by
  unfold sign
  split <;> omega

def total (rs : List (Block same k)) (m : Nat) : Int :=
  (rs.map fun r => r.coeff m).sum

theorem family_bound (rs : List (Block same k)) (m : Nat)
    (hm : ∀ r ∈ rs, m ≤ order r.free) :
    0 ≤ sign ((k+m+1)/2) (total rs m) ∧
    ((∃ r ∈ rs, m = order r.free) → 0 < sign ((k+m+1)/2) (total rs m)) := by
  induction rs with
  | nil => simp [total,sign]
  | cons r rs ih =>
    obtain ⟨hr,pr⟩ := coeff_min r m (hm r (by simp))
    obtain ⟨hs,ps⟩ := ih (fun t h => hm t (by simp [h]))
    have hh : total (r::rs) m = r.coeff m + total rs m := rfl
    rw [hh, signed_add]
    constructor
    · omega
    · rintro ⟨t,ht,he⟩
      rcases List.mem_cons.mp ht with h | h
      · subst t
        have := pr he
        omega
      · have := ps ⟨t,h,he⟩
        omega

theorem nonzero (rs : List (Block same k)) (m : Nat)
    (hm : ∀ r ∈ rs, m ≤ order r.free) (hx : ∃ r ∈ rs, m = order r.free) :
    total rs m ≠ 0 := by
  have h := (family_bound rs m hm).2 hx
  intro he
  simp [he,sign] at h

/-! Local identities used in turning matchings into the cycle. -/

/-- A digon contributes zero to the sum of (length - 2) over the disk. -/
theorem disk {b y i h l d : Int} (matchCount : b = i + l)
    (euler : b + y - d = 2*i + h - 2) (sides : 3*b - 3*y + d = 2*l - h) :
    y = b + 1 ∧ 2*l - h = d - 3 := by omega

/-- In the original triangulation the two signed counts disagree. -/
theorem no_selected_cycle {b y i h l : Int} (matchCount : b = i + l)
    (euler : b + y = 2*i + h - 2) (selected : b - y = 2*l - h) : False := by omega

theorem density {d s j : Int} (hd : 4 ≤ d) (surplus : 3*s ≤ d + 2*j)
    (hj : j = 0 ∨ j = 1) (parity : (s-d)%2 = 0) : s ≤ d-4+2*j := by omega

/-- h changed arrows, r of them originally negative. -/
theorem reversal {c c' b b' h r : Nat} (perm : (c' + h)%2 ≠ c%2)
    (flips : b' + 2*r = b + h) (a : Int) : sign (c'+b') a = -sign (c+b) a := by
  unfold sign
  split <;> split <;> omega

theorem affine_cancel (s : Bool) (n m : Nat) (w u v : Int) :
    weight s n m w - weight s n m (w+u) -
    weight s n m (w+v) + weight s n m (w+u+v) = 0 := by
  cases s <;> by_cases h : (n+m)%2 = 0 <;> simp [weight, h] <;> omega

/-- Number of black incidences on a three-edge cut with the given internal
counts of black-black and white-white exceptional edges. -/
theorem shore {b y h e f : Int} (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (hh : 0 ≤ h ∧ h ≤ 3) (count : 3*(b-y) = 2*(e-f) + 2*h - 3) :
    (e = f ∧ (h = 0 ∨ h = 3)) ∨ (e = 1 ∧ f = 0 ∧ h = 2) ∨
    (e = 0 ∧ f = 1 ∧ h = 1) := by omega

end PairBalance

#print axioms PairBalance.leading
#print axioms PairBalance.orbit_leading
#print axioms PairBalance.weight_linear
#print axioms PairBalance.sign_add
#print axioms PairBalance.common_sign
#print axioms PairBalance.coeff_min
#print axioms PairBalance.signed_add
#print axioms PairBalance.family_bound
#print axioms PairBalance.nonzero
#print axioms PairBalance.disk
#print axioms PairBalance.no_selected_cycle
#print axioms PairBalance.density
#print axioms PairBalance.reversal
#print axioms PairBalance.affine_cancel
#print axioms PairBalance.shore
