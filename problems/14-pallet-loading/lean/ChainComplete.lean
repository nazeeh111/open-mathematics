import ChainTable

/-!
# Finite completeness for recursive chains

The encoder may use one record for every edge of the given finite tree.
It drops zero-capacity children. If one gap fills its entire parent, that
child alone has the parent's capacity and replaces it. These two steps make
every emitted reference point to a smaller positive board and never increase
depth. This proof gives no bound on the number of records.
-/
namespace PalletLoading.ChainRuns
open ChainOrder Chains

variable {W H X Y l n k a b : ℕ} {u : Sides}

private theorem gap_fit (D : Layout X Y l) (i : Fin l) :
    (D.gap i).w ≤ X ∧ (D.gap i).h ≤ Y := by
  have fit := D.within (.inr i)
  change (D.gap i).x + (D.gap i).w ≤ X ∧ (D.gap i).y + (D.gap i).h ≤ Y at fit
  omega

/-- A full-area child has the parent dimensions and the parent count.
For the count, both the packed area and the loss of this child are bounded
above by the corresponding totals. -/
private theorem whole_child (D : Layout X Y l) (m : Fin l → ℕ) {unit : ℕ}
    (tile : 0 < unit) (hx : 0 < X) (hy : 0 < Y)
    (fits : ∀ i, m i * unit ≤ area (D.gap i))
    (mass : n*unit + (∑ j, area (D.gap j)) = X*Y + (∑ j, m j)*unit)
    (i : Fin l) (cover : X*Y ≤ area (D.gap i)) :
    (D.gap i).w = X ∧ (D.gap i).h = Y ∧ m i = n := by
  obtain ⟨wx,hy'⟩ := gap_fit D i
  have ex := Nat.le_of_mul_le_mul_right (cover.trans (Nat.mul_le_mul_left _ hy')) hy
  have ey := Nat.le_of_mul_le_mul_left (cover.trans (Nat.mul_le_mul_right _ wx)) hx
  refine ⟨Nat.le_antisymm wx ex,Nat.le_antisymm hy' ey,Nat.eq_of_mul_eq_mul_right tile ?_⟩
  let waste (j) := area (D.gap j) - m j*unit
  have tally : (∑ j, waste j) + (∑ j, m j)*unit = ∑ j, area (D.gap j) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (fits j)
  have small : waste i ≤ ∑ j, waste j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (waste j)) (Finset.mem_univ i)
  have used : m i*unit ≤ (∑ j, m j)*unit :=
    Nat.mul_le_mul_right _ (Finset.single_le_sum (fun j _ => Nat.zero_le (m j))
      (Finset.mem_univ i))
  have part := D.partition_area
  change area (D.gap i) - m i*unit ≤ ∑ j, waste j at small
  omega

private theorem depth_bound {t d : Fin l → ℕ} (ht : ExactDepth t k)
    (hd : ∀ i, d i ≤ t i) : peak (List.ofFn d) + 1 ≤ k := by
  have hk : 0 < k := by
    rcases ht.2 with h|⟨i,h⟩ <;> omega
  have upper (xs : List ℕ) (h : ∀ x ∈ xs, x < k) : peak xs < k := by
    induction xs with
    | nil => exact hk
    | cons x xs ih =>
      rw [peak]
      exact max_lt (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
  apply upper
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact (hd i).trans_lt (ht.1 i)

/-- Emit a finite derivation after an arbitrary earlier table. The outer
pallet bounds remain fixed throughout the induction. -/
theorem Certified.append (ha : 0 < u.a) (hb : 0 < u.b) (bez : u.Bezout)
    (p : Certified u.a u.b X Y n k) (hn : 0 < n) (wx : X ≤ W) (hy : Y ≤ H) :
    CanAppend W H u X Y n k := by
  induction p with
  | empty => contradiction
  | @chain X Y l n k D aligned m t child depth mass ih =>
    intro initial good
    have tile := Nat.mul_pos ha hb
    have size := (Nat.mul_pos hn tile).trans_le
      (Certified.chain D aligned m t child depth mass).bound
    have xp := Nat.pos_of_mul_pos_right size
    have yp := Nat.pos_of_mul_pos_left size
    have build (i) (pos : 0 < m i) := ih i pos
      ((gap_fit D i).1.trans wx) ((gap_fit D i).2.trans hy)
    by_cases strict : ∀ i, 0 < m i → area (D.gap i) < X*Y
    · obtain ⟨table,c,ext,counts,depths⟩ := append_children good D m t strict build
      have checked := ext.good good
      have bound := depth_bound depth depths
      have amount : (X*Y - (∑ i, area (D.gap i)) +
          (∑ i, c.value Entry.count i)*(u.a*u.b)) / (u.a*u.b) = n := by
        rw [funext counts]
        have part := D.partition_area
        have same : X*Y - (∑ i, area (D.gap i)) + (∑ i, m i)*(u.a*u.b) =
            n*(u.a*u.b) := by omega
        rw [same, Nat.mul_div_cancel _ tile]
      refine ⟨table,_,bound,?_⟩
      rcases aligned with ab|ba
      · obtain ⟨rs,_,pass⟩ := encode_node ha hb bez xp yp checked D ab c false
        rw [amount] at pass
        exact .push ext ⟨X,Y,rs,false⟩ ⟨xp,wx,yp,hy⟩ pass
      · obtain ⟨rs,_,pass⟩ :=
          encode_node (u := u.flip) hb ha bez.flip xp yp checked.flip D ba c true
        rw [show u.flip.a*u.flip.b = u.a*u.b from Nat.mul_comm _ _, amount] at pass
        exact .push ext ⟨X,Y,rs,true⟩ ⟨xp,wx,yp,hy⟩ pass
    · obtain ⟨i,fail⟩ := not_forall.mp strict
      have pos : 0 < m i := by
        by_contra h
        exact fail fun p => False.elim (h p)
      have cover : X*Y ≤ area (D.gap i) := le_of_not_gt (fun lt => fail fun _ => lt)
      obtain ⟨w,h,e⟩ := whole_child D m tile xp yp (fun j => (child j).bound) mass i cover
      have smaller := build i pos
      rw [w,h,e] at smaller
      obtain ⟨before,d,le,append⟩ := smaller initial good
      exact ⟨before,d,le.trans (depth.1 i).le,append⟩

/-- A full program has the requested capacity and can only be shallower
than the original derivation when unnecessary nodes are omitted. -/
theorem read_complete (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (p : Certified a b W H n k) (hn : 0 < n) :
    ∃ program d, d ≤ k ∧ read W H a b program = some ⟨W,H,n,d⟩ := by
  let u := sides (min a b) (max a b)
  have bez : u.Bezout := by
    simpa only [cop.gcd_eq_one, Nat.div_one] using normalized_identity ha b
  have oriented : Certified u.a u.b W H n k := by
    change Certified (min a b) (max a b) W H n k
    rcases le_total a b with ab|ba
    · rw [min_eq_left ab, max_eq_right ab]
      exact p
    · rw [min_eq_right ba, max_eq_left ba]
      exact p.flip
  have ax : 0 < u.a := lt_min ha hb
  have ay : 0 < u.b := ha.trans_le (le_max_left _ _)
  obtain ⟨before,d,bound,append⟩ :=
    Certified.append ax ay bez oriented hn le_rfl le_rfl [] (fun _ mem => by contradiction)
  obtain ⟨program,pass⟩ := append.program []
  rw [replay, List.getLast?_concat] at pass
  exact ⟨program,d,bound,pass⟩

/-- On positive original inputs, existence of an accepted program is
equivalent to a finite normalized integral chain derivation of sufficient
capacity. The same equivalence respects an optional depth bound. It imposes
no length limit on the program. -/
theorem verify_iff {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (limit : Option ℕ) :
    (∃ program, verify A B a b n program limit = true) ↔
      let g := a.gcd b
      ∃ c k, n ≤ c ∧ Certified (a/g) (b/g) (A/g) (B/g) c k ∧
        (∀ j, limit = some j → k ≤ j) := by
  constructor
  · rintro ⟨program,ok⟩
    simp only [verify,Bool.and_eq_true] at ok
    exact accept_sound ok.2
  · rintro ⟨c,k,enough,tree,bound⟩
    have hg := Nat.gcd_pos_of_pos_left b ha
    have ax := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
    have ay := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
    obtain ⟨program,d,le,pass⟩ :=
      read_complete ax ay (Nat.coprime_div_gcd_div_gcd hg) tree (hn.trans_le enough)
    refine ⟨program,?_⟩
    cases limit with
    | none => simp [verify,accept,hA,hB,ha,hb,hn,pass,enough]
    | some j => simp [verify,accept,hA,hB,ha,hb,hn,pass,enough,le.trans (bound j rfl)]

#print axioms Certified.append
#print axioms read_complete
#print axioms verify_iff

end PalletLoading.ChainRuns
