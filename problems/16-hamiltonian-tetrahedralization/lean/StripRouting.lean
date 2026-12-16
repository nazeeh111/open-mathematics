import Std

/-!
Index orders and necessary graph conditions for the marked strip constructions.
No geometry or completeness of the slicing argument is postulated here.
-/
namespace StripRouting

inductive Row where
  | left | right
  deriving DecidableEq

abbrev Column (n : Nat) := Row × Fin n

def neighbor {n} (x y : Column n) : Prop :=
  (x.1 = y.1 ∧ (x.2.val+1 = y.2.val ∨ y.2.val+1 = x.2.val)) ∨
  (x.1 ≠ y.1 ∧ x.2 = y.2)

def rank {n} : Column n → Nat
  | (.left, i) => n-1-i.val
  | (.right, i) => n+i.val

/-- The lower ladder. Enter on the last left cell and leave on the last right. -/
theorem returnRoute (n : Nat) (hn : 0 < n) :
    (∀ x : Column n, rank x < 2*n) ∧
    (∀ x y : Column n, rank x = rank y → x = y) ∧
    (∀ i, i < 2*n → ∃ x : Column n, rank x = i) ∧
    (∀ x y : Column n, rank x+1 = rank y → neighbor x y) ∧
    rank (.left, (⟨n-1, by omega⟩ : Fin n)) = 0 ∧
    rank (.right, (⟨n-1, by omega⟩ : Fin n)) = 2*n-1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, i⟩
    cases a <;> simp only [rank] <;> omega
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    cases a <;> cases b <;> simp_all [rank, Fin.ext_iff] <;> omega
  · intro i hi
    by_cases h : i < n
    · exact ⟨(.left, ⟨n-1-i, by omega⟩), by simp only [rank]; omega⟩
    · exact ⟨(.right, ⟨i-n, by omega⟩), by simp only [rank]; omega⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    cases a <;> cases b <;> simp_all [rank, neighbor, Fin.ext_iff] <;> omega
  · simp [rank]
  · simp only [rank]; omega

/- The graph checks use words of length n+1. Tags can represent a single cell
   (required to occur once) or a whole group of cells (arbitrary multiplicity). -/

def Once {α : Type} (w : Nat → α) (n : Nat) (v : α) : Prop :=
  ∀ i j, i ≤ n → j ≤ n → w i = v → w j = v → i = j

def Next (i j : Nat) : Prop := i+1=j ∨ j+1=i

theorem forced {α : Type} {w : Nat → α} {n i : Nat} {v a : α}
    (lo : 0 < i) (hi : i < n)
    (l : w (i-1) = v ∨ w (i-1) = a)
    (r : w (i+1) = v ∨ w (i+1) = a) (ha : Once w n a) :
    ∃ j, j ≤ n ∧ Next i j ∧ w j = v := by
  rcases l with h | h
  · exact ⟨i-1, by omega, Or.inr (by omega), h⟩
  rcases r with g | g
  · exact ⟨i+1, hi, Or.inl rfl, g⟩
  have := ha (i-1) (i+1) (by omega) hi h g
  omega

/-- Old diagonal. The degree-two side cells have no choice of first neighbor. -/
inductive Old where
  | mid | nearA | nearB | poleA | poleB | other
  deriving DecidableEq

def oldEdge : Old → Old → Bool
  | .nearA, x | x, .nearA => x == .mid || x == .poleA
  | .nearB, x | x, .nearB => x == .mid || x == .poleB
  | _, _ => true

theorem oldFailure (n : Nat) (w : Nat → Old)
    (walk : ∀ i, i < n → oldEdge (w i) (w (i+1)) = true)
    (one : ∀ v, v ≠ .other → Once w n v)
    (a : ∃ i, i < n ∧ w i = .nearA) (b : ∃ i, i < n ∧ w i = .nearB)
    (start : w 0 = .mid) : False := by
  obtain ⟨i, hi, ai⟩ := a
  obtain ⟨j, hj, bj⟩ := b
  have ilo : 0 < i := Nat.pos_of_ne_zero (by intro h; subst i; simp_all)
  have jlo : 0 < j := Nat.pos_of_ne_zero (by intro h; subst j; simp_all)
  have ip := walk (i-1) (by omega)
  have inx := walk i hi
  have jp := walk (j-1) (by omega)
  have jnx := walk j hj
  rw [Nat.sub_add_cancel ilo, ai] at ip
  rw [Nat.sub_add_cancel jlo, bj] at jp
  rw [ai] at inx
  rw [bj] at jnx
  have fA : ∀ x, oldEdge x .nearA = true → x = .mid ∨ x = .poleA := by
    intro x; cases x <;> decide
  have gA : ∀ x, oldEdge .nearA x = true → x = .mid ∨ x = .poleA := by
    intro x; cases x <;> decide
  have fB : ∀ x, oldEdge x .nearB = true → x = .mid ∨ x = .poleB := by
    intro x; cases x <;> decide
  have gB : ∀ x, oldEdge .nearB x = true → x = .mid ∨ x = .poleB := by
    intro x; cases x <;> decide
  obtain ⟨k, kh, nk, wk⟩ := forced ilo hi (fA _ ip) (gA _ inx) (one .poleA (by decide))
  obtain ⟨l, lh, nl, wl⟩ := forced jlo hj (fB _ jp) (gB _ jnx) (one .poleB (by decide))
  have ek := one .mid (by decide) k 0 kh (by omega) wk start
  have el := one .mid (by decide) l 0 lh (by omega) wl start
  unfold Next at nk nl
  have ij : i = j := by omega
  subst j
  simp_all

inductive Cut where
  | X | Y | M | N | gate | pocket | rest
  deriving DecidableEq, Repr

/-- A supergraph on the compressed tags. In particular every transition inside
    either unbounded group is permitted. -/
def edge : Cut → Cut → Bool
  | .X, .Y | .Y, .X | .Y, .M | .M, .Y | .M, .N | .N, .M
  | .N, .X | .X, .N | .N, .gate | .gate, .N
  | .M, .rest | .rest, .M | .gate, .pocket | .pocket, .gate
  | .gate, .rest | .rest, .gate | .pocket, .pocket | .rest, .rest => true
  | _, _ => false

/-- A path starting at X cannot finish at the gate or in its pocket. -/
theorem switchedFailure (n : Nat) (w : Nat → Cut)
    (walk : ∀ i, i < n → edge (w i) (w (i+1)) = true)
    (one : ∀ v, v ≠ .pocket → v ≠ .rest → Once w n v)
    (allY : ∃ i, i ≤ n ∧ w i = .Y)
    (allN : ∃ i, i ≤ n ∧ w i = .N)
    (allR : ∃ i, i ≤ n ∧ w i = .rest)
    (start : w 0 = .X)
    (last : w n = .gate ∨ w n = .pocket) : False := by
  obtain ⟨i, hi, yi⟩ := allY
  obtain ⟨j, hj, nj⟩ := allN
  obtain ⟨k, hk, rk⟩ := allR
  have ilo : 0 < i := Nat.pos_of_ne_zero (by intro h; subst i; simp_all)
  have ine : i ≠ n := by intro h; subst i; rcases last with h|h <;> simp_all
  have ihi : i < n := by omega
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro h; subst j; simp_all)
  have jne : j ≠ n := by intro h; subst j; rcases last with h|h <;> simp_all
  have jh : j < n := by omega
  have yL := walk (i-1) (by omega)
  have yR := walk i ihi
  rw [Nat.sub_add_cancel ilo, yi] at yL
  rw [yi] at yR
  have yl : ∀ x, edge x .Y = true → x = .X ∨ x = .M := by
    intro x; cases x <;> decide
  have yr : ∀ x, edge .Y x = true → x = .X ∨ x = .M := by
    intro x; cases x <;> decide
  obtain ⟨q, hq, nx, xq⟩ := forced ilo ihi (yl _ yL) (yr _ yR)
    (one .M (by decide) (by decide))
  have q0 := one .X (by decide) (by decide) q 0 hq (by omega) xq start
  unfold Next at nx
  have ei : i = 1 := by omega
  subst i
  have nn : j ≠ 1 := by intro h; subst j; simp_all
  have nL := walk (j-1) (by omega)
  have nR := walk j jh
  rw [Nat.sub_add_cancel jp, nj] at nL
  rw [nj] at nR
  have ex : ∀ l, l ≤ n → 0 < l → w l ≠ .X := by
    intro l hl hp hx
    have := one .X (by decide) (by decide) l 0 hl (by omega) hx start
    omega
  have nl : ∀ x, edge x .N = true → x ≠ .X → x = .M ∨ x = .gate := by
    intro x; cases x <;> decide
  have nr : ∀ x, edge .N x = true → x ≠ .X → x = .M ∨ x = .gate := by
    intro x; cases x <;> decide
  obtain ⟨v, hv, nv, mv⟩ := forced jp jh (nl _ nL (ex _ (by omega) (by omega)))
    (nr _ nR (ex _ (by omega) (by omega))) (one .gate (by decide) (by decide))
  have m2 : w 2 = .M := by
    rcases yr _ yR with h|h
    · exact False.elim (ex 2 (by omega) (by decide) h)
    · exact h
  have v2 := one .M (by decide) (by decide) v 2 hv (by omega) mv m2
  unfold Next at nv
  have ej : j = 3 := by omega
  subst j
  have gate4 : w 4 = .gate := by
    rcases nr _ nR (ex _ (by omega) (by omega)) with h|h
    · have := one .M (by decide) (by decide) 4 2 (by omega) (by omega) h m2
      omega
    · exact h
  have big : 4 < k := by
    by_cases h : 4 < k
    · exact h
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp_all
  have stay : ∀ l, k ≤ l → l ≤ n → w l = .rest := by
    intro l
    induction l with
    | zero => intro h; omega
    | succ i ih =>
        intro hi h
        by_cases eq : i + 1 = k
        · exact eq.symm ▸ rk
        have a := walk i h
        rw [ih (by omega) (by omega)] at a
        have step : ∀ x, edge .rest x = true → x = .M ∨ x = .gate ∨ x = .rest := by
          intro x; cases x <;> decide
        rcases step _ a with hm|hg|hr
        · have := one .M (by decide) (by decide) (i+1) 2 h (by omega) hm m2
          omega
        · have := one .gate (by decide) (by decide) (i+1) 4 h (by omega) hg gate4
          omega
        · exact hr
  have finalRest := stay n hk (by omega)
  rcases last with h|h <;> simp_all

#print axioms returnRoute
#print axioms oldFailure
#print axioms switchedFailure

end StripRouting
