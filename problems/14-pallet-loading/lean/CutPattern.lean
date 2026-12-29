import CutChain

/-! Recursive first-order patterns, with the optional chain rule.

A pattern records attainable counts and rectangle dimensions. It does
not need to retain an absolute origin. Each constructor uses the local
coordinates of its own piece. Reflection can be applied independently
at any node, since the reflected pieces have the same dimensions.
The wheel parameters split the horizontal extent as x+m+e and the
vertical extent as t+l+h. All six lengths may be zero. -/

namespace PalletLoading.Cuts

/-- Use R = ℝ for real cuts, R = ℕ after rounding. Setting extra to
false permits only empty and single-tile leaves. Setting it to true
also permits a chain with arbitrary real packings in its proper gaps. -/
inductive Pattern (b : ℕ) (extra : Bool) {R : Type} [Zero R] [Add R] [LE R] [NatCast R] :
    R → R → ℕ → Prop
  | empty {W H : R} (w : 0≤W) (h : 0≤H) : Pattern b extra W H 0
  | single {W H : R}
      (fit : ((3:ℕ):R)≤W ∧ (b:R)≤H ∨ (b:R)≤W ∧ ((3:ℕ):R)≤H) :
      Pattern b extra W H 1
  | next {U V H : R} {i j : ℕ}
      (left : Pattern b extra U H i) (right : Pattern b extra V H j) :
      Pattern b extra (U+V) H (i+j)
  | above {W U V : R} {i j : ℕ}
      (bottom : Pattern b extra W U i) (top : Pattern b extra W V j) :
      Pattern b extra W (U+V) (i+j)
  | wheel {x m e t l h : R} {i j k p q : ℕ}
      (sw : Pattern b extra x (t+l) i) (nw : Pattern b extra (x+m) h j)
      (se : Pattern b extra (m+e) t k) (ne : Pattern b extra e (l+h) p)
      (mid : Pattern b extra m l q) :
      Pattern b extra (x+m+e) (t+l+h) (i+j+k+p+q)
  | chain {W H n : ℕ} (enabled : extra=true) (c : ChainLeaf b W H n) :
      Pattern b extra (W:R) (H:R) n

variable {b W H n : ℕ} {extra : Bool}
namespace Pattern
variable {u v : ℝ}

theorem nonneg (z : Pattern b extra u v n) : 0≤u ∧ 0≤v := by
  induction z with
  | empty w h => exact ⟨w,h⟩
  | single fit =>
    rcases fit with ⟨w,h⟩|⟨w,h⟩ <;>
      exact ⟨(Nat.cast_nonneg _).trans w,(Nat.cast_nonneg _).trans h⟩
  | next _ _ left right => exact ⟨add_nonneg left.1 right.1,left.2⟩
  | above _ _ bottom top => exact ⟨bottom.1,add_nonneg bottom.2 top.2⟩
  | wheel _ _ _ _ _ sw nw se ne mid =>
    exact ⟨add_nonneg (add_nonneg sw.1 mid.1) ne.1,add_nonneg (add_nonneg se.2 mid.2) nw.2⟩
  | chain _ _ => exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩

/-- The four-coordinate version of the cut. Nonnegative children imply
that each coordinate lies in the required closed interval. -/
theorem five_cut {x a t c W H : ℝ} {i j k p q : ℕ}
    (sw : Pattern b extra x c i) (nw : Pattern b extra a (H-c) j)
    (se : Pattern b extra (W-x) t k) (ne : Pattern b extra (W-a) (H-t) p)
    (mid : Pattern b extra (a-x) (c-t) q) :
    0≤x ∧ x≤a ∧ a≤W ∧ 0≤t ∧ t≤c ∧ c≤H ∧ Pattern b extra W H (i+j+k+p+q) := by
  refine ⟨sw.nonneg.1,sub_nonneg.mp mid.nonneg.1,sub_nonneg.mp ne.nonneg.1,
    se.nonneg.2,sub_nonneg.mp mid.nonneg.2,sub_nonneg.mp nw.nonneg.2,?_⟩
  have e1 : x+(a-x)=a := by ring
  have e2 : t+(c-t)=c := by ring
  have e3 : (a-x)+(W-a)=W-x := by ring
  have e4 : (c-t)+(H-c)=H-t := by ring
  have z := Pattern.wheel (x:=x) (m:=a-x) (e:=W-a) (t:=t) (l:=c-t) (h:=H-c)
    (i:=i) (j:=j) (k:=k) (p:=p) (q:=q)
    (by rw [e2];exact sw) (by rw [e1];exact nw)
    (by rw [e3];exact se) (by rw [e4];exact ne) mid
  rw [e1,e2,show a+(W-a)=W by ring,show c+(H-c)=H by ring] at z
  exact z

/-- The opposite sense uses the same five dimension pairs in the
horizontally reflected order. -/
theorem reflected {x m e t l h : ℝ} {i j k p q : ℕ}
    (sw : Pattern b extra (x+m) t i) (nw : Pattern b extra x (l+h) j)
    (se : Pattern b extra e (t+l) k) (ne : Pattern b extra (m+e) h p)
    (mid : Pattern b extra m l q) :
    Pattern b extra (x+m+e) (t+l+h) (i+j+k+p+q) := by
  rw [add_comm x m] at sw
  rw [add_comm m e] at ne
  simpa only [add_comm,add_assoc,add_left_comm] using Pattern.wheel se ne sw nw mid

/-- Exchanging the two axes also exchanges the side order inside a chain. -/
theorem transpose (z : Pattern b extra u v n) : Pattern b extra v u n := by
  induction z with
  | empty w h => exact .empty h w
  | single fit =>
    rcases fit with a|a
    · exact .single (Or.inr a.symm)
    · exact .single (Or.inl a.symm)
  | next _ _ left right => exact .above left right
  | above _ _ bottom top => exact .next bottom top
  | @wheel x m e t l h i j k p q _ _ _ _ _ sw nw se ne mid =>
    rw [add_comm m e] at se
    rw [add_comm x m] at nw
    simpa only [add_comm,add_assoc,add_left_comm] using Pattern.wheel se sw ne nw mid
  | chain enabled c => exact .chain enabled c.transpose

/-- Floor both endpoints in one global coordinate system, even if the
current origin is negative. -/
noncomputable def extent (x w : ℝ) := (⌊x+w⌋-⌊x⌋).toNat

private theorem integral (x : ℝ) (w : ℕ) : extent x (w:ℝ)=w := by
  unfold extent
  rw [Int.floor_add_natCast]
  omega

private theorem retains (x : ℝ) {w : ℝ} {k : ℕ} (h : (k:ℝ)≤w) : k≤extent x w := by
  have le := Int.floor_mono (show x+k≤x+w by linarith)
  rw [Int.floor_add_natCast] at le
  unfold extent
  omega

private theorem join (x : ℝ) {w h : ℝ} (a : 0≤w) (c : 0≤h) :
    extent x (w+h)=extent x w+extent (x+w) h := by
  have := Int.floor_mono (show x≤x+w by linarith)
  have := Int.floor_mono (show x+w≤x+w+h by linarith)
  unfold extent
  rw [← add_assoc]
  omega

/-- Rounding every boundary in the same frame preserves all counts.
The chain rule is exact because its width and height are integral.
Gap fillings may already have arbitrary real translations. -/
theorem floor_at (z : Pattern b extra u v n) (X Y : ℝ) :
    Pattern b extra (extent X u) (extent Y v) n := by
  induction z generalizing X Y with
  | empty _ _ => exact .empty (Nat.zero_le _) (Nat.zero_le _)
  | single fit =>
    rcases fit with ⟨w,h⟩|⟨w,h⟩
    · exact .single (Or.inl ⟨retains X w,retains Y h⟩)
    · exact .single (Or.inr ⟨retains X w,retains Y h⟩)
  | @next u v h i j left right a c =>
    rw [join X left.nonneg.1 right.nonneg.1]
    exact .next (a X Y) (c (X+u) Y)
  | @above w u v i j bottom top a c =>
    rw [join Y bottom.nonneg.2 top.nonneg.2]
    exact .above (a X Y) (c X (Y+u))
  | @wheel x m e t l h i j k p q sw nw se ne mid a c d f g =>
    have x0 := sw.nonneg.1
    have m0 := mid.nonneg.1
    have e0 := ne.nonneg.1
    have t0 := se.nonneg.2
    have l0 := mid.nonneg.2
    have h0 := nw.nonneg.2
    rw [join X (add_nonneg x0 m0) e0,join X x0 m0,
        join Y (add_nonneg t0 l0) h0,join Y t0 l0]
    refine Pattern.wheel ?_ ?_ ?_ ?_ (g (X+x) (Y+t))
    · rw [← join Y t0 l0]
      exact a X Y
    · rw [← join X x0 m0]
      exact c X (Y+(t+l))
    · have z := d (X+x) Y
      rw [join (X+x) m0 e0,add_assoc X x m] at z
      exact z
    · have z := f (X+(x+m)) (Y+t)
      rw [join (Y+t) l0 h0,add_assoc Y t l] at z
      exact z
  | chain enabled c =>
    rw [integral,integral]
    exact .chain enabled c

theorem round (z : Pattern b extra (W:ℝ) (H:ℝ) n) : Pattern b extra W H n := by
  have t := z.floor_at 0 0
  rw [integral,integral] at t
  exact t

private theorem split_count {i j n : ℕ} (h : n≤i+j) :
    ∃ a c, a≤i ∧ c≤j ∧ a+c=n :=
  ⟨min i n,n-min i n,by omega⟩

/-- Keeping any smaller number is allowed inside the same class. -/
theorem restrict (z : Pattern b extra u v n) {a : ℕ} (le : a≤n) :
    Pattern b extra u v a := by
  induction z generalizing a with
  | empty w h =>
    rw [show a=0 by omega]
    exact .empty w h
  | single fit =>
    by_cases h : a=1
    · rw [h]
      exact .single fit
    · rw [show a=0 by omega]
      exact .empty (Pattern.single (extra:=extra) fit).nonneg.1
        (Pattern.single (extra:=extra) fit).nonneg.2
  | next _ _ left right =>
    obtain ⟨i,j,h,k,rfl⟩ := split_count le
    exact .next (left h) (right k)
  | above _ _ bottom top =>
    obtain ⟨i,j,h,k,rfl⟩ := split_count le
    exact .above (bottom h) (top k)
  | wheel _ _ _ _ _ sw nw se ne mid =>
    obtain ⟨w,q,wa,hq,rfl⟩ := split_count le
    obtain ⟨u,p,ua,hp,rfl⟩ := split_count wa
    obtain ⟨v,k,va,hk,rfl⟩ := split_count ua
    obtain ⟨i,j,hi,hj,rfl⟩ := split_count va
    exact .wheel (sw hi) (nw hj) (se hk) (ne hp) (mid hq)
  | chain enabled c =>
    obtain ⟨D,h,m,p,q,cost⟩ := c
    exact .chain enabled (.make D h m p q
      ((Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _).trans cost))

end Pattern

#print axioms Pattern.five_cut
#print axioms Pattern.transpose
#print axioms Pattern.round
#print axioms Pattern.restrict
end PalletLoading.Cuts
