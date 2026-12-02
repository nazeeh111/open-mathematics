import MapFolding
import WeakOrderLift

/-!
Bridge between the weak-order refinement argument and the finite
three-row grid. Certificate hypotheses are the prescribed crease
directions, their signed equations, and Maekawa on the input labels.
-/

namespace MapFolding.WeakOrderGrid

open MapFolding.WeakOrderLift

def point (c : Cell n) : Point := (c.1.val,c.2.val)

private theorem point_fits (c : Cell n) : InGrid 3 n (point c) :=
  ⟨c.1.isLt,c.2.isLt⟩

private theorem point_injective {x y : Cell n} (eq : point x = point y) : x = y :=
  Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

private def pageOf : Side → Page
  | .bottom => .vertical 0
  | .top => .vertical 1
  | .right => .horizontal 0
  | .left => .horizontal 1

private theorem page_unique {x y : Side} (eq : pageOf x = pageOf y) : x = y := by
  cases x <;> cases y <;> simp [pageOf] at eq ⊢

private structure Bare (n : Nat) where
  first : Cell n
  second : Cell n
  side : Side

private def bare : Segment n → Bare n
  | .inl (r,c) => ⟨(r.castSucc,c),(r.succ,c),if r.val%2 == 0 then .bottom else .top⟩
  | .inr (r,c) =>
    ⟨(r,⟨c.val,by have := c.isLt; omega⟩),
      (r,⟨c.val+1,by have := c.isLt; omega⟩),
      if c.val%2 == 0 then .right else .left⟩

private def inputMountain (mv : Assignment n) : Segment n → Bool
  | .inl e => mv.horizontalMountain e
  | .inr e => mv.verticalMountain e

private def decoded (e : Bare n) (isMountain : Bool) : Crease n :=
  if (e.first.1.val + e.first.2.val) % 2 == 0 then
    if isMountain then ⟨e.first,e.second,e.side⟩ else ⟨e.second,e.first,e.side⟩
  else
    if isMountain then ⟨e.second,e.first,e.side⟩ else ⟨e.first,e.second,e.side⟩

private theorem segment_decoded (mv : Assignment n) (e : Segment n) :
    mv.segment e = decoded (bare e) (inputMountain mv e) := by
  cases e with
  | inl e =>
    rcases e with ⟨r,c⟩
    rfl
  | inr e =>
    rcases e with ⟨r,c⟩
    rfl

private theorem side_vertical (j : Nat) :
    pageOf (if j%2 == 0 then .bottom else .top) = .vertical (j%2) := by
  by_cases even : j%2 = 0
  · simp [pageOf, even]
  · have odd : j%2 = 1 := by omega
    simp [pageOf, odd]

private theorem side_horizontal (j : Nat) :
    pageOf (if j%2 == 0 then .right else .left) = .horizontal (j%2) := by
  by_cases even : j%2 = 0
  · simp [pageOf, even]
  · have odd : j%2 = 1 := by omega
    simp [pageOf, odd]

private theorem bare_step (e : Segment n) :
    Step (point (bare e).first) (point (bare e).second) (pageOf (bare e).side) := by
  cases e with
  | inl e =>
    rcases e with ⟨r,c⟩
    change Step (r.val,c.val) (r.val+1,c.val)
      (pageOf (if r.val%2 == 0 then .bottom else .top))
    rw [side_vertical]
    exact Step.south r.val c.val
  | inr e =>
    rcases e with ⟨r,c⟩
    change Step (r.val,c.val) (r.val,c.val+1)
      (pageOf (if c.val%2 == 0 then .right else .left))
    rw [side_horizontal]
    exact Step.east r.val c.val

private theorem same_side (mv : Assignment n) (e : Segment n) :
    (mv.segment e).side = (bare e).side := by
  rw [segment_decoded]
  unfold decoded
  split <;> split <;> rfl

private theorem segment_endpoints (mv : Assignment n) (e : Segment n) :
    ((mv.segment e).lower = (bare e).first ∧ (mv.segment e).upper = (bare e).second) ∨
    ((mv.segment e).lower = (bare e).second ∧ (mv.segment e).upper = (bare e).first) := by
  rw [segment_decoded]
  unfold decoded
  split <;> split <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩

private theorem segment_step (mv : Assignment n) (e : Segment n) :
    Step (point (mv.segment e).lower) (point (mv.segment e).upper) (pageOf (mv.segment e).side) := by
  rw [same_side]
  rcases segment_endpoints mv e with ⟨low,high⟩ | ⟨low,high⟩ <;> rw [low, high]
  · exact bare_step e
  · exact (bare_step e).reverse

/-- Every grid-neighbor step is the underlying step of an actual segment. -/
private theorem step_bare {p q : Point} {page : Page}
    (pBound : InGrid 3 n p) (qBound : InGrid 3 n q) (step : Step p q page) :
    ∃ e : Segment n, pageOf (bare e).side = page ∧
      ((point (bare e).first = p ∧ point (bare e).second = q) ∨
       (point (bare e).first = q ∧ point (bare e).second = p)) := by
  cases step with
  | east r c =>
    have high : c+1 < n := qBound.2
    refine ⟨.inr (⟨r,pBound.1⟩,⟨c,by omega⟩), ?_,Or.inl ⟨rfl,rfl⟩⟩
    exact side_horizontal c
  | west r c =>
    have high : c+1 < n := pBound.2
    refine ⟨.inr (⟨r,pBound.1⟩,⟨c,by omega⟩), ?_,Or.inr ⟨rfl,rfl⟩⟩
    exact side_horizontal c
  | south r c =>
    have high : r+1 < 3 := qBound.1
    refine ⟨.inl (⟨r,by omega⟩,⟨c,pBound.2⟩), ?_,Or.inl ⟨rfl,rfl⟩⟩
    exact side_vertical r
  | north r c =>
    have high : r+1 < 3 := pBound.1
    refine ⟨.inl (⟨r,by omega⟩,⟨c,pBound.2⟩), ?_,Or.inr ⟨rfl,rfl⟩⟩
    exact side_vertical r

private theorem step_segment (mv : Assignment n) {p q : Point} {page : Page}
    (pBound : InGrid 3 n p) (qBound : InGrid 3 n q) (step : Step p q page) :
    ∃ e : Segment n, pageOf (mv.segment e).side = page ∧
      ((point (mv.segment e).lower = p ∧ point (mv.segment e).upper = q) ∨
       (point (mv.segment e).lower = q ∧ point (mv.segment e).upper = p)) := by
  obtain ⟨e, side, order⟩ := step_bare pBound qBound step
  refine ⟨e,(congrArg pageOf (same_side mv e)).trans side,?_⟩
  rcases segment_endpoints mv e with ⟨low,high⟩ | ⟨low,high⟩ <;> rw [low, high]
  · exact order
  · rcases order with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩

def Respects (mv : Assignment n) (rank : Point → Nat) : Prop :=
  ∀ e, rank (point (mv.segment e).lower) < rank (point (mv.segment e).upper)

def Signed (mv : Assignment n) (rank : Point → Nat) : Prop :=
  ∀ e f : Segment n, (mv.segment e).side = (mv.segment f).side →
    signed₂ (rank (point (mv.segment e).lower)) (rank (point (mv.segment e).upper))
      (rank (point (mv.segment f).lower)) (rank (point (mv.segment f).upper)) = 0

/-- The four input labels at every interior vertex have odd mountain count. -/
def Maekawa (mv : Assignment n) : Prop :=
  ∀ (r c : Nat) (rBound : r+1 < 3) (cBound : c+1 < n),
    ((mv.verticalMountain (⟨r,by omega⟩,⟨c,by omega⟩)).toNat +
      (mv.verticalMountain (⟨r+1,rBound⟩,⟨c,by omega⟩)).toNat +
      (mv.horizontalMountain (⟨r,by omega⟩,⟨c,by omega⟩)).toNat +
      (mv.horizontalMountain (⟨r,by omega⟩,⟨c+1,cBound⟩)).toNat)%2 = 1

private theorem strict_of_respects (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) : StrictNeighbors 3 n rank := by
  intro p q page pp qq step equal
  obtain ⟨e,_,order⟩ := step_segment mv pp qq step
  have strict := directions e
  rcases order with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> rw [lo, hi, equal] at strict <;>
    exact Nat.lt_irrefl _ strict

private theorem directed_step_segment (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) {p q : Point} {page : Page}
    (pp : InGrid 3 n p) (qq : InGrid 3 n q) (step : Step p q page) (earlier : rank p < rank q) :
    ∃ e : Segment n, pageOf (mv.segment e).side = page ∧
      point (mv.segment e).lower = p ∧ point (mv.segment e).upper = q := by
  obtain ⟨e,side,order⟩ := step_segment mv pp qq step
  rcases order with forward | ⟨lo,hi⟩
  · exact ⟨e,side,forward⟩
  · have strict := directions e
    rw [lo,hi] at strict
    exact False.elim (Nat.lt_asymm earlier strict)

private theorem signed_of_certificate (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) (certificate : Signed mv rank) : SignedPages 3 n rank := by
  intro a b c d page aa bb cc dd ab cd abUp cdUp
  obtain ⟨e,p₁,elo,ehi⟩ := directed_step_segment mv directions aa bb ab abUp
  obtain ⟨f,p₂,flo,fhi⟩ := directed_step_segment mv directions cc dd cd cdUp
  have same := page_unique (p₁.trans p₂.symm)
  simpa only [elo,ehi,flo,fhi] using certificate e f same

private def predicted (rank : Point → Nat) (e : Bare n) : Bool :=
  let forward := decide (rank (point e.first) < rank (point e.second))
  if (e.first.1.val+e.first.2.val)%2 = 0 then forward else !forward

private theorem label_of_direction (rank : Point → Nat) (e : Bare n) (label : Bool)
    (direction : rank (point (decoded e label).lower) < rank (point (decoded e label).upper)) :
    label = predicted rank e := by
  by_cases parity : (e.first.1.val+e.first.2.val)%2 = 0
  · cases label with
    | false =>
      have previous : rank (point e.second) < rank (point e.first) := by
        simpa [decoded, parity] using direction
      simp [predicted,parity,Nat.not_lt_of_ge (Nat.le_of_lt previous)]
    | true =>
      have forward : rank (point e.first) < rank (point e.second) := by
        simpa [decoded, parity] using direction
      simp [predicted,parity,forward]
  · cases label with
    | false =>
      have forward : rank (point e.first) < rank (point e.second) := by
        simpa [decoded, parity] using direction
      simp [predicted,parity,forward]
    | true =>
      have previous : rank (point e.second) < rank (point e.first) := by
        simpa [decoded, parity] using direction
      simp [predicted,parity,Nat.not_lt_of_ge (Nat.le_of_lt previous)]

private theorem all_labels_from_rank (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) (e : Segment n) :
    inputMountain mv e = predicted rank (bare e) := by
  have respects := directions e
  rw [segment_decoded] at respects
  exact label_of_direction rank (bare e) (inputMountain mv e) respects

theorem transverse_label_from_rank (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) (r : Fin 2) (c : Fin n) :
    mv.horizontalMountain (r,c) = verticalMountain rank r.val c.val :=
  all_labels_from_rank mv directions (.inl (r,c))

theorem longitudinal_label_from_rank (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) (r : Fin 3) (c : Fin (n-1)) :
    mv.verticalMountain (r,c) = horizontalMountain rank r.val c.val :=
  all_labels_from_rank mv directions (.inr (r,c))

private theorem legal_from_certificate (mv : Assignment n) {rank : Point → Nat}
    (directions : Respects mv rank) (maekawa : Maekawa mv) : LegalSquares 3 n rank := by
  intro r c rBound cBound
  have h₀ := longitudinal_label_from_rank mv directions ⟨r,by omega⟩ ⟨c,by omega⟩
  have h₁ := longitudinal_label_from_rank mv directions ⟨r+1,rBound⟩ ⟨c,by omega⟩
  have v₀ := transverse_label_from_rank mv directions ⟨r,by omega⟩ ⟨c,by omega⟩
  have v₁ := transverse_label_from_rank mv directions ⟨r,by omega⟩ ⟨c+1,cBound⟩
  have parity := maekawa r c rBound cBound
  rw [h₀,h₁,v₀,v₁] at parity
  exact parity

/-- The canonical refinement is a valid stack for the very same input
assignment. The certificate needs only the prescribed strict directions,
signed equations on physical same-side segments, and input Maekawa. -/
theorem weak_certificate_valid_stack (mv : Assignment n) (rank : Point → Nat)
    (directions : Respects mv rank) (signed : Signed mv rank) (maekawa : Maekawa mv) :
    ValidStack mv (fun a b => RefinedBelow rank (point a) (point b)) := by
  obtain ⟨irreflexive,transitive,total⟩ := refined_strict_total_order rank
  have strict : StrictNeighbors 3 n rank := @strict_of_respects n mv rank directions
  have legal := legal_from_certificate mv directions maekawa
  have signedPages : SignedPages 3 n rank := @signed_of_certificate n mv rank directions signed
  refine ⟨fun c => irreflexive (point c),
    fun {a b c} => transitive (point a) (point b) (point c), ?_, ?_, ?_⟩
  · intro a b unequal
    exact total (point a) (point b) (fun same => unequal (point_injective same))
  · intro e
    exact Or.inl (directions e)
  · intro e f same
    have second := segment_step mv f
    rw [← same] at second
    exact refined_noncrossing strict legal signedPages
      (point_fits (mv.segment e).lower) (point_fits (mv.segment e).upper)
      (point_fits (mv.segment f).lower) (point_fits (mv.segment f).upper)
      (segment_step mv e) second (directions e) (directions f)

theorem weak_certificate_has_rank (mv : Assignment n) (rank : Point → Nat)
    (directions : Respects mv rank) (signed : Signed mv rank) (maekawa : Maekawa mv) :
    ∃ rank', check mv rank' = true :=
  (exists_rank_iff_validStack mv).mpr ⟨_, weak_certificate_valid_stack mv rank directions signed maekawa⟩

end MapFolding.WeakOrderGrid
