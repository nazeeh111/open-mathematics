import CutCompose
import CutPattern
import FiveBlockBoundary

/-! The recursive five-block exclusion and the enlarged rule. The
unrestricted optimum is included in the same statement for comparison.
No depth or description length bound is imposed. -/

namespace PalletLoading.Cuts
variable {b d W H n J r : ℕ} {extra : Bool}

namespace Pattern

/-- In particular, allowing cuts with real coordinates does not exclude
any integral pattern. -/
theorem cast (p : Pattern b extra W H n) : Pattern b extra (W:ℝ) (H:ℝ) n := by
  induction p with
  | empty _ _ => exact .empty (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | single fit =>
    rcases fit with ⟨w,h⟩|⟨w,h⟩
    · exact .single (Or.inl ⟨Nat.cast_le.mpr w,Nat.cast_le.mpr h⟩)
    · exact .single (Or.inr ⟨Nat.cast_le.mpr w,Nat.cast_le.mpr h⟩)
  | next _ _ left right =>
    rw [Nat.cast_add]
    exact .next left right
  | above _ _ bottom top =>
    rw [Nat.cast_add]
    exact .above bottom top
  | wheel _ _ _ _ _ sw nw se ne mid =>
    simp only [Nat.cast_add] at sw nw se ne ⊢
    exact .wheel sw nw se ne mid
  | chain enabled c => exact .chain enabled c

theorem integer_iff : Pattern b extra (W:ℝ) (H:ℝ) n ↔ Pattern b extra W H n :=
  ⟨round,cast⟩

private theorem one_tile (fit : 3≤W ∧ b≤H ∨ b≤W ∧ 3≤H) : RealPacks W H 3 b 1 := by
  apply real_iff_nat.mpr
  rcases fit with h|h
  · refine ⟨fun _ => 3,fun _ => b,fun _ => 0,fun _ => 0,
      fun _ => Or.inl ⟨rfl,rfl⟩,fun _ => by simp [h],?_⟩
    intro i j ne
    exact (ne (Subsingleton.elim i j)).elim
  · refine ⟨fun _ => b,fun _ => 3,fun _ => 0,fun _ => 0,
      fun _ => Or.inr ⟨rfl,rfl⟩,fun _ => by simp [h],?_⟩
    intro i j ne
    exact (ne (Subsingleton.elim i j)).elim

/-- Structural induction works also for cuts which collapse after
flooring, so no minimal-counterexample assumption is needed. -/
theorem controlled (p : Pattern b extra W H n) (s : Side b) :
    ∃ D, Closed b W H n D := by
  induction p with
  | empty _ _ =>
    refine base s (real_iff_nat.mpr ?_) (by decide)
    exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | single fit => exact base s (one_tile fit) le_rfl
  | next _ _ left right =>
    obtain ⟨_,a⟩ := left
    obtain ⟨_,c⟩ := right
    exact ⟨_,a.next s c⟩
  | above _ _ bottom top =>
    obtain ⟨_,a⟩ := bottom
    obtain ⟨_,c⟩ := top
    exact ⟨_,a.above s c⟩
  | wheel _ _ _ _ _ sw nw se ne mid =>
    obtain ⟨_,a⟩ := sw
    obtain ⟨_,c⟩ := nw
    obtain ⟨_,e⟩ := se
    obtain ⟨_,f⟩ := ne
    obtain ⟨_,g⟩ := mid
    exact ⟨_,Closed.wheel s a c e f g⟩
  | @chain w h k _ c =>
    have := Regions.upper (c.sound s) s.pos
    exact ⟨w*h-k*(3*b),c.closed s (by omega)⟩

/-- Every admitted pattern yields a packing in the real-position model. -/
theorem sound (p : Pattern b extra (W:ℝ) (H:ℝ) n) (s : Side b) :
    RealPacks W H 3 b n := by
  obtain ⟨_,q⟩ := p.round.controlled s
  exact q.pack

private theorem repeatX (p : Pattern b extra W H n) (k : ℕ) :
    Pattern b extra (k*W) H (k*n) := by
  induction k with
  | zero =>
    rw [zero_mul,zero_mul]
    exact .empty (by decide) (Nat.zero_le _)
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact .next ih p

private theorem repeatY (p : Pattern b extra W H n) (k : ℕ) :
    Pattern b extra W (k*H) (k*n) := by
  induction k with
  | zero =>
    rw [zero_mul,zero_mul]
    exact .empty (Nat.zero_le _) (by decide)
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact .above ih p

/-- A full grid can be cut down to individual tiles. -/
theorem grid (w h i j : ℕ) (shape : w=3 ∧ h=b ∨ w=b ∧ h=3) :
    Pattern b extra (i*w) (j*h) (i*j) := by
  have p : Pattern b extra w h 1 := .single (by
    change 3≤w ∧ b≤h ∨ b≤w ∧ 3≤h
    omega)
  simpa only [mul_one] using (p.repeatY j).repeatX i

/-- The matching lower construction uses one trim and one horizontal
cut. Its two rectangles have heights 2b and b+r. -/
theorem lower (s : Side b) (mod3 : r%3=2) (J : ℕ) :
    Pattern b extra (3*J*b+1) (3*b+r) (J*(3*b+r)) := by
  let k := (b+r)/3
  have eq : 3*k=b+r := by
    have := s.residue
    unfold k
    omega
  have low := grid (b:=b) (extra:=extra) 3 b (J*b) 2 (Or.inl ⟨rfl,rfl⟩)
  have high := grid (b:=b) (extra:=extra) b 3 (3*J) k (Or.inr ⟨rfl,rfl⟩)
  rw [show J*b*3=3*J*b by ring] at low
  rw [mul_comm k 3,eq] at high
  have all := low.above high
  have cnt : J*b*2+3*J*k=J*(3*b+r) := by linarith only [congrArg (J*·) eq]
  rw [cnt,show 2*b+(b+r)=3*b+r by ring] at all
  simpa only [add_zero] using all.next
    (Pattern.empty (W:=1) (by decide) (Nat.zero_le (3*b+r)))

/-- The upper bound for either rule, allowing arbitrary real cuts at
every level. All auxiliary children in a chain may be unrestricted. -/
theorem upper (s : Side b) (mod3 : r%3=2) (small : r≤b-2)
    (p : Pattern b extra (↑(3*J*b+1 : ℕ):ℝ) (↑(3*b+r : ℕ):ℝ) n) :
    n≤J*(3*b+r) := by
  obtain ⟨D,c⟩ := p.round.controlled s
  have big := s.big
  have cap := FiveBlockFamily.area_upper (by omega : r<3*b) c.pack
  by_contra! high
  have eq : n=J*(3*b+r)+1 := by omega
  have a := c.area
  rw [eq,FiveBlockFamily.area_identity] at a
  have dr : D=r := by omega
  exact c.excluded J rfl (by rw [dr]) (by rw [dr,mod3]) (by rwa [dr])

theorem criterion (s : Side b) (mod3 : r%3=2) (small : r≤b-2)
    (extra : Bool) (J n : ℕ) :
    Pattern b extra (↑(3*J*b+1 : ℕ):ℝ) (↑(3*b+r : ℕ):ℝ) n ↔ n≤J*(3*b+r) :=
  ⟨fun p => p.upper s mod3 small,fun le => (lower s mod3 J).cast.restrict le⟩

end Pattern

/-- Finite real guillotine and five-block cuts with empty or single-tile
leaves, for tiles of sides 3 and b. -/
def FirstOrder (W H b n : ℕ) := Pattern b false (W:ℝ) (H:ℝ) n

/-- The same real cuts with chains also available at every node.
Each proper gap may contain an arbitrary real packing. -/
def Enlarged (W H b n : ℕ) := Pattern b true (W:ℝ) (H:ℝ) n

/-- Full comparison at every count, including both exceptional cases. -/
theorem separation (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (mod3 : r%3=2) (small : r≤b-2) (n : ℕ) :
    let W := 3*J*b+1
    let H := 3*b+r
    (FirstOrder W H b n ↔ n≤J*H) ∧
    (Enlarged W H b n ↔ n≤J*H) ∧
    (RealPacks W H 3 b n ↔ n≤J*H+(if 2≤J ∧ 5≤r then 1 else 0)) := by
  have s : Side b := ⟨by omega,by omega⟩
  exact ⟨Pattern.criterion s mod3 small false J n,Pattern.criterion s mod3 small true J n,
    FiveBlockFamily.unrestricted side hd hj mod3 small n⟩

/-- At the top admissible height the two restricted rules miss one tile. -/
theorem top (side : b=3*d+1) (hd : 2≤d) (hj : 2≤J) (n : ℕ) :
    let W := 3*J*b+1
    let H := 4*b-2
    (FirstOrder W H b n ↔ n≤J*H) ∧
    (Enlarged W H b n ↔ n≤J*H) ∧
    (RealPacks W H 3 b n ↔ n≤J*H+1) := by
  have p := separation (J:=J) (r:=b-2) side hd (by omega) (by omega) le_rfl n
  dsimp only at p ⊢
  rw [if_pos (by omega : 2≤J ∧ 5≤b-2),show 3*b+(b-2)=4*b-2 by omega] at p
  exact p

theorem example43 (n : ℕ) :
    (FirstOrder 43 26 7 n ↔ n≤52) ∧
    (Enlarged 43 26 7 n ↔ n≤52) ∧
    (RealPacks 43 26 3 7 n ↔ n≤53) :=
  top (b:=7) (d:=2) (J:=2) rfl (by decide) (by decide) n

/-- The loss persists with unbounded binary exponents on both walls. -/
theorem exponential (i j n : ℕ) :
    let b := 3*2^(i+1)+1
    let J := 2^(j+1)
    let W := 3*J*b+1
    let H := 4*b-2
    (FirstOrder W H b n ↔ n≤J*H) ∧
    (Enlarged W H b n ↔ n≤J*H) ∧
    (RealPacks W H 3 b n ↔ n≤J*H+1) := by
  have big (k : ℕ) : 2≤2^(k+1) := by
    have : 0<(2:ℕ)^k := pow_pos (by decide) _
    rw [pow_succ]
    omega
  exact top rfl (big i) (big j) n

#print axioms Pattern.integer_iff
#print axioms Pattern.controlled
#print axioms Pattern.sound
#print axioms Pattern.lower
#print axioms Pattern.upper
#print axioms Pattern.criterion
#print axioms separation
#print axioms top
#print axioms example43
#print axioms exponential

end PalletLoading.Cuts
