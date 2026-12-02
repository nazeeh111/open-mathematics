import Std

/-!
Transport of tied weak ranks on the four matching pages. Opposite row
and column parities permit inward paired walks to a unit square, where
the induced mountain/valley labels violate Maekawa.
-/

namespace MapFolding.WeakOrderLift

abbrev Point := Nat × Nat

inductive Page where
  | horizontal : Nat → Page
  | vertical : Nat → Page

inductive Step : Point → Point → Page → Prop where
  | east (r c : Nat) : Step (r,c) (r,c+1) (.horizontal (c%2))
  | west (r c : Nat) : Step (r,c+1) (r,c) (.horizontal (c%2))
  | south (r c : Nat) : Step (r,c) (r+1,c) (.vertical (r%2))
  | north (r c : Nat) : Step (r+1,c) (r,c) (.vertical (r%2))

def InGrid (rows cols : Nat) (p : Point) : Prop :=
  p.1 < rows ∧ p.2 < cols

def Transport (rows cols : Nat) (rank : Point → Nat) : Prop :=
  ∀ {p q u v page}, InGrid rows cols p → InGrid rows cols q →
    InGrid rows cols u → InGrid rows cols v →
    rank p = rank q → Step p u page → Step q v page → rank u = rank v

private theorem inward (limit : Nat) (linked : Nat → Nat → Prop)
    (move : ∀ x y, x+1 < y → y < limit → (y-x)%2 = 1 →
      linked x y → linked (x+1) (y-1))
    (start distance : Nat) (fits : start+distance < limit) (odd : distance%2 = 1)
    (initial : linked start (start+distance)) :
    ∃ j, start ≤ j ∧ j+1 ≤ start+distance ∧
      j+(j+1) = start+(start+distance) ∧ linked j (j+1) := by
  induction distance using Nat.strongRecOn generalizing start with
  | ind d ih =>
    by_cases adjacent : d = 1
    · subst d
      exact ⟨start,by omega,by omega,rfl,initial⟩
    · have longer : 2 < d := by omega
      have target : start+1+(d-2) = start+d-1 := by omega
      have next : linked (start+1) (start+1+(d-2)) := by
        rw [target]
        exact move start (start+d) (by omega) fits (by omega) initial
      obtain ⟨j,lo,hi,sum,eq⟩ := ih (d-2) (by omega) (start+1) (by omega) (by omega) next
      exact ⟨j,by omega,by omega,by omega,eq⟩

/-- Opposite row parities give the same vertical page for the two inward
steps. The paired walk ends at neighboring rows and preserves their sum. -/
theorem rows_toward_center {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) {r s c d : Nat}
    (p : InGrid rows cols (r,c)) (q : InGrid rows cols (s,d))
    (ordered : r < s) (odd : (s-r)%2 = 1) (tie : rank (r,c) = rank (s,d)) :
    ∃ j, r ≤ j ∧ j+1 ≤ s ∧ j+(j+1) = r+s ∧ rank (j,c) = rank (j+1,d) := by
  let linked (x y : Nat) := rank (x,c) = rank (y,d)
  have move (x y : Nat) (separated : x+1 < y) (fits : y < rows)
      (parity : (y-x)%2 = 1) (eq : linked x y) : linked (x+1) (y-1) := by
    have yNext : y-1+1 = y := by omega
    have same : (y-1)%2 = x%2 := by omega
    refine transport (p := (x,c)) (q := (y,d)) (u := (x+1,c)) (v := (y-1,d))
      (page := .vertical (x%2)) ⟨by omega,p.2⟩ ⟨fits,q.2⟩
      ⟨by omega,p.2⟩ ⟨by omega,q.2⟩ eq ?_ ?_
    · exact Step.south x c
    · simpa only [yNext, same] using Step.north (y-1) d
  have endpoint : r+(s-r) = s := by omega
  simpa only [endpoint] using
    inward rows linked move r (s-r) (by simpa only [endpoint] using q.1) odd
      (by simpa only [linked, endpoint] using tie)

/-- Opposite column parities give the same horizontal page for the inward
pair, independently of how the rows are ordered. -/
theorem columns_toward_center {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) {r s c d : Nat}
    (p : InGrid rows cols (r,c)) (q : InGrid rows cols (s,d))
    (ordered : c < d) (odd : (d-c)%2 = 1) (tie : rank (r,c) = rank (s,d)) :
    ∃ j, c ≤ j ∧ j+1 ≤ d ∧ j+(j+1) = c+d ∧ rank (r,j) = rank (s,j+1) := by
  let linked (x y : Nat) := rank (r,x) = rank (s,y)
  have move (x y : Nat) (separated : x+1 < y) (fits : y < cols)
      (parity : (y-x)%2 = 1) (eq : linked x y) : linked (x+1) (y-1) := by
    have yNext : y-1+1 = y := by omega
    have same : (y-1)%2 = x%2 := by omega
    refine transport (p := (r,x)) (q := (s,y)) (u := (r,x+1)) (v := (s,y-1))
      (page := .horizontal (x%2)) ⟨p.1,by omega⟩ ⟨q.1,fits⟩
      ⟨p.1,by omega⟩ ⟨q.1,by omega⟩ eq ?_ ?_
    · exact Step.east r x
    · simpa only [yNext, same] using Step.west s (y-1)
  have endpoint : c+(d-c) = d := by omega
  simpa only [endpoint] using
    inward cols linked move c (d-c) (by simpa only [endpoint] using q.2) odd
      (by simpa only [linked, endpoint] using tie)

private def mountain (r c : Nat) (forward : Bool) : Bool :=
  if (r+c)%2 = 0 then forward else !forward

def horizontalMountain (rank : Point → Nat) (r c : Nat) : Bool :=
  mountain r c (decide (rank (r,c) < rank (r,c+1)))

def verticalMountain (rank : Point → Nat) (r c : Nat) : Bool :=
  mountain r c (decide (rank (r,c) < rank (r+1,c)))

/-- Induced labels on a unit square have an odd mountain count. -/
def LegalSquares (rows cols : Nat) (rank : Point → Nat) : Prop :=
  ∀ r c, r+1 < rows → c+1 < cols →
    ((horizontalMountain rank r c).toNat + (horizontalMountain rank (r+1) c).toNat +
      (verticalMountain rank r c).toNat + (verticalMountain rank r (c+1)).toNat)%2 = 1

def StrictNeighbors (rows cols : Nat) (rank : Point → Nat) : Prop :=
  ∀ {p q page}, InGrid rows cols p → InGrid rows cols q →
    Step p q page → rank p ≠ rank q

/-- Two tied diagonals and a strict edge on a unit square give four
equal induced MV labels. -/
theorem square_labels_agree (rank : Point → Nat) (r c : Nat)
    (first : rank (r,c) = rank (r+1,c+1)) (second : rank (r,c+1) = rank (r+1,c))
    (strict : rank (r,c) ≠ rank (r,c+1)) :
    horizontalMountain rank r c = horizontalMountain rank (r+1) c ∧
    horizontalMountain rank r c = verticalMountain rank r c ∧
    horizontalMountain rank r c = verticalMountain rank r (c+1) := by
  by_cases even : (r+c)%2 = 0
  · have rowOdd : (r+1+c)%2 ≠ 0 := by omega
    have colOdd : (r+(c+1))%2 ≠ 0 := by omega
    by_cases earlier : rank (r,c) < rank (r,c+1)
    · have reverse : ¬ rank (r,c+1) < rank (r,c) := by omega
      simp [horizontalMountain, verticalMountain, mountain, ← first, ← second,
        even, rowOdd, colOdd, earlier, reverse]
    · have reverse : rank (r,c+1) < rank (r,c) := by omega
      simp [horizontalMountain, verticalMountain, mountain, ← first, ← second,
        even, rowOdd, colOdd, earlier, reverse]
  · have rowEven : (r+1+c)%2 = 0 := by omega
    have colEven : (r+(c+1))%2 = 0 := by omega
    by_cases earlier : rank (r,c) < rank (r,c+1)
    · have reverse : ¬ rank (r,c+1) < rank (r,c) := by omega
      simp [horizontalMountain, verticalMountain, mountain, ← first, ← second,
        even, rowEven, colEven, earlier, reverse]
    · have reverse : rank (r,c+1) < rank (r,c) := by omega
      simp [horizontalMountain, verticalMountain, mountain, ← first, ← second,
        even, rowEven, colEven, earlier, reverse]

/-- A tie on either diagonal transports to the other diagonal on the
horizontal page. All induced labels are then equal, contradicting legality. -/
theorem diagonal_tie_impossible {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) (strict : StrictNeighbors rows cols rank)
    (legal : LegalSquares rows cols rank) {r c : Nat} (rBound : r+1 < rows)
    (cBound : c+1 < cols)
    (diagonal : rank (r,c) = rank (r+1,c+1) ∨ rank (r,c+1) = rank (r+1,c)) : False := by
  have p00 : InGrid rows cols (r,c) := ⟨by omega,by omega⟩
  have p01 : InGrid rows cols (r,c+1) := ⟨by omega,cBound⟩
  have p10 : InGrid rows cols (r+1,c) := ⟨rBound,by omega⟩
  have p11 : InGrid rows cols (r+1,c+1) := ⟨rBound,cBound⟩
  have paired :
      rank (r,c) = rank (r+1,c+1) ∧ rank (r,c+1) = rank (r+1,c) := by
    rcases diagonal with first | other
    · exact ⟨first,transport p00 p11 p01 p10 first (Step.east r c) (Step.west (r+1) c)⟩
    · exact ⟨transport p01 p10 p00 p11 other (Step.west r c) (Step.east (r+1) c),other⟩
  obtain ⟨h,v₀,v₁⟩ := square_labels_agree rank r c paired.1 paired.2
    (strict p00 p01 (Step.east r c))
  have parity := legal r c rBound cBound
  rw [← h, ← v₀, ← v₁] at parity
  cases bit : horizontalMountain rank r c <;> simp [bit] at parity

private theorem ordered_rows_cannot_tie {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) (strict : StrictNeighbors rows cols rank)
    (legal : LegalSquares rows cols rank) {r s c d : Nat}
    (p : InGrid rows cols (r,c)) (q : InGrid rows cols (s,d))
    (rowOrder : r < s) (rowOpposite : r%2 ≠ s%2) (colOpposite : c%2 ≠ d%2)
    (tie : rank (r,c) = rank (s,d)) : False := by
  obtain ⟨j,_,jBelow,_,midTie⟩ :=
    rows_toward_center transport p q rowOrder (by omega) tie
  have midRow : j+1 < rows := Nat.lt_of_le_of_lt jBelow q.1
  have pMid : InGrid rows cols (j,c) := ⟨by omega,p.2⟩
  have qMid : InGrid rows cols (j+1,d) := ⟨midRow,q.2⟩
  by_cases colOrder : c < d
  · obtain ⟨h,_,hBelow,_,central⟩ :=
      columns_toward_center transport pMid qMid colOrder (by omega) midTie
    exact diagonal_tie_impossible transport strict legal midRow
      (Nat.lt_of_le_of_lt hBelow q.2) (Or.inl central)
  · have reverse : d < c := by omega
    obtain ⟨h,_,hBelow,_,central⟩ :=
      columns_toward_center transport qMid pMid reverse (by omega) midTie.symm
    exact diagonal_tie_impossible transport strict legal midRow
      (Nat.lt_of_le_of_lt hBelow p.2) (Or.inr central.symm)

/-- On a legal grid, a tie cannot join points whose row parities differ
and whose column parities also differ. -/
theorem opposite_coordinate_parities_cannot_tie {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) (strict : StrictNeighbors rows cols rank)
    (legal : LegalSquares rows cols rank) {p q : Point}
    (pBound : InGrid rows cols p) (qBound : InGrid rows cols q)
    (rowOpposite : p.1%2 ≠ q.1%2) (colOpposite : p.2%2 ≠ q.2%2) :
    rank p ≠ rank q := by
  rcases p with ⟨r,c⟩
  rcases q with ⟨s,d⟩
  intro tie
  change r%2 ≠ s%2 at rowOpposite
  by_cases rowOrder : r < s
  · exact ordered_rows_cannot_tie transport strict legal pBound qBound rowOrder
      rowOpposite colOpposite tie
  · have reverse : s < r := by omega
    exact ordered_rows_cannot_tie transport strict legal qBound pBound reverse
      (Ne.symm rowOpposite) (Ne.symm colOpposite) tie.symm

/-- In any tie group, two members of the same checkerboard parity have
the same row parity and the same column parity. -/
theorem tied_checkerboard_coordinate_parities {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) (strict : StrictNeighbors rows cols rank)
    (legal : LegalSquares rows cols rank) {p q : Point}
    (pBound : InGrid rows cols p) (qBound : InGrid rows cols q)
    (checkerboard : (p.1+p.2)%2 = (q.1+q.2)%2)
    (tie : rank p = rank q) :
    p.1%2 = q.1%2 ∧ p.2%2 = q.2%2 := by
  by_cases sameRow : p.1%2 = q.1%2
  · exact ⟨sameRow,by omega⟩
  · have oppositeColumn : p.2%2 ≠ q.2%2 := by omega
    exact False.elim (opposite_coordinate_parities_cannot_tie
      transport strict legal pBound qBound sameRow oppositeColumn tie)

def checkerboard (p : Point) : Nat := (p.1+p.2)%2

def RowMajor (p q : Point) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- The local tie-break puts the even cells in row-major order, then the
odd cells in reverse row-major order. -/
def TieBefore (p q : Point) : Prop :=
  (checkerboard p = 0 ∧ checkerboard q = 1) ∨
    (checkerboard p = 0 ∧ checkerboard q = 0 ∧ RowMajor p q) ∨
    (checkerboard p = 1 ∧ checkerboard q = 1 ∧ RowMajor q p)

theorem checkerboard_flips {p q : Point} {page : Page} (edge : Step p q page) :
    checkerboard p + checkerboard q = 1 := by
  cases edge <;> simp only [checkerboard, Prod.fst, Prod.snd] <;> omega

private theorem row_major_transport {p q u v : Point} {first second : Page}
    (pEdge : Step p u first) (qEdge : Step q v second) (same : first = second)
    (rows : p.1%2 = q.1%2) (columns : p.2%2 = q.2%2) :
    RowMajor p q ↔ RowMajor u v := by
  cases pEdge <;> cases qEdge <;> simp [RowMajor] at same rows columns ⊢ <;> omega

/-- On identically matched tied groups, the canonical tie-break reverses
the endpoint order on every page. -/
theorem tie_break_antitone {rows cols : Nat} {rank : Point → Nat}
    (transport : Transport rows cols rank) (strict : StrictNeighbors rows cols rank)
    (legal : LegalSquares rows cols rank)
    {p q u v : Point} {page : Page}
    (pBound : InGrid rows cols p) (qBound : InGrid rows cols q)
    (pEdge : Step p u page) (qEdge : Step q v page) (tie : rank p = rank q) :
    TieBefore p q ↔ TieBefore v u := by
  have pp := checkerboard_flips pEdge
  have qq := checkerboard_flips qEdge
  by_cases pEven : checkerboard p = 0 <;> by_cases qEven : checkerboard q = 0
  · have uOdd : checkerboard u = 1 := by omega
    have vOdd : checkerboard v = 1 := by omega
    have same : checkerboard p = checkerboard q := pEven.trans qEven.symm
    obtain ⟨row,col⟩ :=
      tied_checkerboard_coordinate_parities transport strict legal pBound qBound same tie
    simpa [TieBefore, pEven, qEven, uOdd, vOdd] using
      row_major_transport pEdge qEdge rfl row col
  · have qOdd : checkerboard q = 1 := by omega
    have uOdd : checkerboard u = 1 := by omega
    have vEven : checkerboard v = 0 := by omega
    simp [TieBefore, pEven, qOdd, uOdd, vEven]
  · have pOdd : checkerboard p = 1 := by omega
    have uEven : checkerboard u = 0 := by omega
    have vOdd : checkerboard v = 1 := by omega
    simp [TieBefore, pOdd, qEven, uEven, vOdd]
  · have pOdd : checkerboard p = 1 := by omega
    have qOdd : checkerboard q = 1 := by omega
    have uEven : checkerboard u = 0 := by omega
    have vEven : checkerboard v = 0 := by omega
    have same : checkerboard q = checkerboard p := qOdd.trans pOdd.symm
    obtain ⟨row,col⟩ :=
      tied_checkerboard_coordinate_parities transport strict legal qBound pBound same tie.symm
    simpa [TieBefore, pOdd, qOdd, uEven, vEven] using
      row_major_transport qEdge pEdge rfl row col

/-- The weak-order comparison, scaled by two to avoid fractions. -/
def comparison₂ (a b : Nat) : Int :=
  if a = b then 1 else if a < b then 2 else 0

def signed₂ (a b c d : Nat) : Int :=
  comparison₂ a c - comparison₂ a d - comparison₂ b c + comparison₂ b d

def GroupAlternates (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

def GroupPairs (a b c d : Nat) : Prop :=
  (a = c ∧ b = d) ∨
    (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ ¬ GroupAlternates a b c d)

private theorem comparison₂_mod (a b : Nat) :
    comparison₂ a b % 2 = (if a = b then 1 else 0) := by
  by_cases same : a = b <;> by_cases earlier : a < b <;> simp [comparison₂, same, earlier]

private theorem comparison₂_up {a b : Nat} (h : a < b) : comparison₂ a b = 2 := by
  simp [comparison₂, h, Nat.ne_of_lt h]

private theorem comparison₂_down {a b : Nat} (h : b < a) : comparison₂ a b = 0 := by
  simp [comparison₂, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

/-- A vanishing weak-order signed equation pairs the endpoint groups
identically or keeps them disjoint and nonalternating. -/
theorem signed_pairs {a b c d : Nat} (ab : a < b) (cd : c < d) (eq : signed₂ a b c d = 0) :
    GroupPairs a b c d := by
  have parity :
      ((if a = c then 1 else 0) - (if a = d then 1 else 0) -
        (if b = c then 1 else 0) + (if b = d then 1 else 0) : Int) % 2 = 0 := by
    rw [← comparison₂_mod a c, ← comparison₂_mod a d,
      ← comparison₂_mod b c, ← comparison₂_mod b d]
    unfold signed₂ at eq
    omega
  by_cases ac : a = c
  · by_cases bd : b = d
    · exact Or.inl ⟨ac,bd⟩
    · have ad : a ≠ d := by omega
      have bc : b ≠ c := by omega
      simp [ac,ad,bc,bd, Nat.ne_of_lt cd, Nat.ne_of_gt cd] at parity
  · by_cases ad : a = d
    · have bc : b ≠ c := by omega
      have bd : b ≠ d := by omega
      simp [ac,ad,bc,bd, Nat.ne_of_lt cd, Nat.ne_of_gt cd] at parity
    · by_cases bc : b = c
      · have bd : b ≠ d := by omega
        simp [ac,ad,bc,bd, Nat.ne_of_lt cd, Nat.ne_of_gt cd] at parity
      · by_cases bd : b = d
        · simp [ac,ad,bc,bd, Nat.ne_of_lt cd, Nat.ne_of_gt cd] at parity
        · refine Or.inr ⟨ac,ad,bc,bd,?_⟩
          rintro (⟨x,y,z⟩ | ⟨x,y,z⟩)
          · unfold signed₂ at eq
            rw [comparison₂_up x, comparison₂_up (by omega : a < d),
              comparison₂_down y, comparison₂_up z] at eq
            omega
          · unfold signed₂ at eq
            rw [comparison₂_down x, comparison₂_up y,
              comparison₂_down (by omega : c < b), comparison₂_down z] at eq
            omega

def SignedPages (rows cols : Nat) (rank : Point → Nat) : Prop :=
  ∀ {a b c d page}, InGrid rows cols a → InGrid rows cols b → InGrid rows cols c →
    InGrid rows cols d → Step a b page → Step c d page → rank a < rank b → rank c < rank d →
    signed₂ (rank a) (rank b) (rank c) (rank d) = 0

theorem Step.reverse {p q : Point} {page : Page} (edge : Step p q page) : Step q p page := by
  cases edge with
  | east r c => exact .west r c
  | west r c => exact .east r c
  | south r c => exact .north r c
  | north r c => exact .south r c

/-- Solve the same-page transport condition directly from the weak-order
signed equations and strictness of each hinge. -/
theorem transport_of_signed {rows cols : Nat} {rank : Point → Nat}
    (strict : StrictNeighbors rows cols rank) (signed : SignedPages rows cols rank) :
    Transport rows cols rank := by
  intro p q u v page pp qq uu vv tie h₁ h₂
  have first := strict pp uu h₁
  have second := strict qq vv h₂
  rcases Nat.lt_or_gt_of_ne first with up | down <;>
    rcases Nat.lt_or_gt_of_ne second with up' | down'
  · rcases signed_pairs up up' (signed pp uu qq vv h₁ h₂ up up') with same | apart
    · exact same.2
    · exact False.elim (apart.1 tie)
  · rcases signed_pairs up down' (signed pp uu vv qq h₁ h₂.reverse up down') with same | apart
    · omega
    · exact False.elim (apart.2.1 tie)
  · rcases signed_pairs down up' (signed uu pp qq vv h₁.reverse h₂ down up') with same | apart
    · omega
    · exact False.elim (apart.2.2.1 tie)
  · rcases signed_pairs down down' (signed uu pp vv qq h₁.reverse h₂.reverse down down') with same | apart
    · exact same.1
    · exact False.elim (apart.2.2.2.1 tie)

private theorem tie_irreflexive (p : Point) : ¬ TieBefore p p := by
  unfold TieBefore RowMajor
  omega

private theorem tie_transitive {p q r : Point} (pq : TieBefore p q) (qr : TieBefore q r) :
    TieBefore p r := by
  unfold TieBefore RowMajor at *
  omega

private theorem tie_total {p q : Point} (different : p ≠ q) : TieBefore p q ∨ TieBefore q p := by
  rcases p with ⟨r,c⟩
  rcases q with ⟨s,d⟩
  have distinct : ¬(r = s ∧ c = d) := fun h => different (Prod.ext h.1 h.2)
  simp only [TieBefore, RowMajor, checkerboard, Prod.fst, Prod.snd]
  omega

/-- Refine weak ranks by putting the canonical tie-break within each group. -/
def RefinedBelow (rank : Point → Nat) (p q : Point) : Prop :=
  rank p < rank q ∨ (rank p = rank q ∧ TieBefore p q)

theorem refined_strict_total_order (rank : Point → Nat) :
    (∀ p, ¬ RefinedBelow rank p p) ∧
    (∀ p q r, RefinedBelow rank p q → RefinedBelow rank q r → RefinedBelow rank p r) ∧
    (∀ p q, p ≠ q → RefinedBelow rank p q ∨ RefinedBelow rank q p) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    simp [RefinedBelow, tie_irreflexive p]
  · intro p q r pq qr
    rcases pq with less | ⟨eqP,tieP⟩ <;> rcases qr with next | ⟨eqQ,tieQ⟩
    · exact Or.inl (Nat.lt_trans less next)
    · exact Or.inl (eqQ ▸ less)
    · exact Or.inl (eqP.symm ▸ next)
    · exact Or.inr ⟨eqP.trans eqQ,tie_transitive tieP tieQ⟩
  · intro p q different
    rcases Nat.lt_trichotomy (rank p) (rank q) with less | equal | greater
    · exact Or.inl (Or.inl less)
    · exact (tie_total different).elim (fun h => Or.inl (Or.inr ⟨equal,h⟩))
        (fun h => Or.inr (Or.inr ⟨equal.symm,h⟩))
    · exact Or.inr (Or.inl greater)

private theorem refined_lt_of_different {rank : Point → Nat} {p q : Point}
    (direction : RefinedBelow rank p q) (different : rank p ≠ rank q) : rank p < rank q :=
  direction.elim id (fun h => False.elim (different h.1))

private theorem tie_of_refined_same {rank : Point → Nat} {p q : Point}
    (direction : RefinedBelow rank p q) (same : rank p = rank q) : TieBefore p q :=
  direction.elim (fun h => False.elim (Nat.ne_of_lt h same)) And.right

def AlternatesIn (before : Point → Point → Prop) (a b c d : Point) : Prop :=
  (before a c ∧ before c b ∧ before b d) ∨ (before c a ∧ before a d ∧ before d b)

/-- Canonically refining a legal signed weak order rules out both
alternating orders of any two directed physical hinges on the same page. -/
theorem refined_noncrossing {rows cols : Nat} {rank : Point → Nat}
    (strict : StrictNeighbors rows cols rank) (legal : LegalSquares rows cols rank)
    (signed : SignedPages rows cols rank) {a b c d : Point} {page : Page}
    (pa : InGrid rows cols a) (pb : InGrid rows cols b)
    (pc : InGrid rows cols c) (pd : InGrid rows cols d)
    (edge₁ : Step a b page) (edge₂ : Step c d page)
    (directed₁ : rank a < rank b) (directed₂ : rank c < rank d) :
    ¬ AlternatesIn (RefinedBelow rank) a b c d := by
  have paired := signed_pairs directed₁ directed₂ (signed pa pb pc pd edge₁ edge₂ directed₁ directed₂)
  rcases paired with ⟨sameLow,sameHigh⟩ | ⟨ac,ad,bc,bd,separate⟩
  · have reverses := tie_break_antitone (transport_of_signed strict signed) strict legal
      pa pc edge₁ edge₂ sameLow
    rintro (⟨ac,_,bd⟩ | ⟨ca,_,db⟩)
    · have dbTie := reverses.mp (tie_of_refined_same ac sameLow)
      exact tie_irreflexive b (tie_transitive (tie_of_refined_same bd sameHigh) dbTie)
    · have acTie := reverses.mpr (tie_of_refined_same db sameHigh.symm)
      exact tie_irreflexive a (tie_transitive acTie (tie_of_refined_same ca sameLow.symm))
  · rintro (⟨x,y,z⟩ | ⟨x,y,z⟩)
    · exact separate (Or.inl ⟨refined_lt_of_different x ac,refined_lt_of_different y (Ne.symm bc),
        refined_lt_of_different z bd⟩)
    · exact separate (Or.inr ⟨refined_lt_of_different x (Ne.symm ac),refined_lt_of_different y ad,
        refined_lt_of_different z (Ne.symm bd)⟩)

end MapFolding.WeakOrderLift
