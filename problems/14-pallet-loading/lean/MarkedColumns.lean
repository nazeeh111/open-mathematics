import MarkedLayout

/-! Complete column sweeps and exact counts of the vacant positions.
The source can be any ordinary real-coordinate packing. A single
integral packing serves all choices of the marked columns. -/
namespace PalletLoading.Marked
open Lines

variable {a b W H n K w : ℕ} {B : Fin n → Box}

def Inside (W w : ℕ) (xs : Origins) : Prop :=
  ∀ p ∈ xs, axis p.1 w ⊆ axis 0 W

theorem origins_inside (g : Good B W H a b) (is : List (Fin n)) :
    Inside W b (origins B b true is) ∧ Inside W a (origins B b false is) := by
  induction is with
  | nil => simp [Inside,origins]
  | cons i is ih =>
    rcases kinds g i with ⟨wide,_⟩|⟨nt,tall,_⟩
    · have fits : axis (B i).x b ⊆ axis 0 W := wide ▸ g.xL i
      simp [Inside,origins,wide,fits] at ih ⊢
      exact ih
    · have fits : axis (B i).x a ⊆ axis 0 W := tall ▸ g.xL i
      simp [Inside,origins,nt,fits] at ih ⊢
      exact ih

private theorem number_hits {x y : ℕ} (fits : axis x w ⊆ axis 0 W) :
    ∑ t ∈ Finset.range W, (if hit t w (x,y) then 1 else 0 : ℕ) = w := by
  rw [← Finset.card_filter]
  have as_set : {t ∈ Finset.range W | hit t w (x,y) = true} = axis x w := by
    ext t
    rw [Finset.mem_filter]
    have lt (e : t ∈ axis x w) : t ∈ Finset.range W := by
      have := axis_mem.mp (fits e)
      simp
      omega
    have present : hit t w (x,y) = true ↔ t ∈ axis x w := by
      simp [hit,axis_mem]
    exact ⟨fun z => present.mp z.2,fun z => ⟨lt z,present.mpr z⟩⟩
  rw [as_set,axis_card]

theorem hit_sum {xs : Origins} (ok : Inside W w xs) :
    ∑ t ∈ Finset.range W, (xs.filter (hit t w)).length = w * xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨fits,rest⟩ : axis x w ⊆ axis 0 W ∧ Inside W w xs := by
      simpa [Inside] using ok
    have decomp (t : ℕ) :
        (((x,y)::xs).filter (hit t w)).length =
          (xs.filter (hit t w)).length + (if hit t w (x,y) then 1 else 0) := by
      cases eq : hit t w (x,y) <;> simp [eq]
    simp_rw [decomp]
    rw [Finset.sum_add_distrib,ih rest,number_hits fits,List.length_cons,Nat.mul_succ]

theorem fit_length {h w l : ℕ} {xs : Origins} {s : Pieces} (ok : Fits h w xs l s) :
    (word s).length = xs.length := by
  rw [← contacts h w l,ok,signal,List.length_map,List.length_map]

def whole (H : ℕ) (select : ℕ → Bool) (t : ℕ) : Window := ⟨0,H,select t⟩

def column (B : Fin n → Box) (a b H : ℕ) (select : ℕ → Bool) (t : ℕ) :=
  rowAt B a b t (whole H select t)

def columns (B : Fin n → Box) (a b W H : ℕ) (select : ℕ → Bool) :=
  (List.range W).map (column B a b H select)

theorem column_uniform (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (select : ℕ → Bool) :
    Uniform a b (firstTiles B b) (secondTiles B b) (columns B a b W H select) := by
  unfold columns
  rw [List.range_eq_range']
  exact consecutive pa pb g (whole H select) 0 W
    (fun i _ _ => full_window pa pb g i _)

theorem column_bound (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (select : ℕ → Bool) :
    boundedHeight a b H (columns B a b W H select) := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  exact (at_window pa pb g (full_window pa pb g t (select t))).1.le

private theorem vacancy_sum (a b : ℕ) (f : ℕ → Line) (W : ℕ) :
    vacancies a b ((List.range W).map f) = ∑ t ∈ Finset.range W, (vacancy a b (f t)).length := by
  have sum (xs : List ℕ) :
      vacancies a b (xs.map f) = (xs.map (fun t => (vacancy a b (f t)).length)).sum := by
    induction xs with
    | nil => rfl
    | cons t ts ih => rw [List.map_cons,vacancies,ih,List.map_cons,List.sum_cons]
  rw [sum,← List.sum_toFinset _ List.nodup_range]
  rw [show (List.range W).toFinset = Finset.range W by ext i; simp]

theorem blank_count (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (area : W*H = n*(a*b)+K) (select : ℕ → Bool) :
    vacancies a b ((columns B a b W H select).map Row.primary) = K := by
  let xs := firstTiles B b
  let ys := secondTiles B b
  let f := Row.primary ∘ column B a b H select
  have localCount (t : ℕ) : a*(xs.filter (hit t b)).length +
      b*(ys.filter (hit t a)).length + (vacancy a b (f t)).length = H := by
    obtain ⟨he,hx,hy⟩ := at_window pa pb g (full_window pa pb g t (select t))
    let r := column B a b H select t
    have cover : height a b r.primary.pieces = a*(word r.primary.pieces).length +
        b*(word r.secondary.pieces).length + (vacancy a b r.primary).length :=
      coverage a b 0 r.profile
    have ex : (word r.primary.pieces).length = (xs.filter (hit t b)).length :=
      fit_length hx
    have ey : (word r.secondary.pieces).length = (ys.filter (hit t a)).length :=
      fit_length hy
    rw [ex,ey] at cover
    exact cover.symm.trans he
  have big := Finset.sum_congr (s₁:=Finset.range W) rfl (fun t _ => localCount t)
  obtain ⟨left,right⟩ := origins_inside g (sorted B)
  have su : ∑ t ∈ Finset.range W, (xs.filter (hit t b)).length = b * xs.length :=
    hit_sum left
  have sv : ∑ t ∈ Finset.range W, (ys.filter (hit t a)).length = a * ys.length :=
    hit_sum right
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    su,sv,Finset.sum_const,Finset.card_range,smul_eq_mul] at big
  have both : xs.length + ys.length = n := by
    have counts := origin_count B b (sorted B)
    rw [sorted,List.length_mergeSort,List.length_finRange] at counts
    exact counts
  have covered : a*(b*xs.length) + b*(a*ys.length) = n*(a*b) := by
    rw [← both]
    ring
  rw [covered,area] at big
  unfold columns
  rw [List.map_map,vacancy_sum]
  exact Nat.add_left_cancel big

/-- Turning a marked profile back into tile origins gives exactly the
original positions of both orientations touching that column. -/
def recoverOrigins (a b t : ℕ) (p : Row) : Origins × Origins :=
  ((locate a b Piece.phase p.lo p.primary.pieces).map (origin t b),
   (locate b a Piece.phase p.lo p.secondary.pieces).map (origin t a))

theorem column_origins (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (select : ℕ → Bool) (t : ℕ) :
    recoverOrigins a b t (column B a b H select t) =
    ((firstTiles B b).filter (hit t b),(secondTiles B b).filter (hit t a)) := by
  obtain ⟨-,x,y⟩ := at_window pa pb g (full_window pa pb g t (select t))
  unfold Fits at x y
  unfold recoverOrigins column whole
  rw [x,y,origins_on_line,origins_on_line]

/-- Completeness of the typed marked-column data. The count of integer
fields excludes the separately listed coordinates of the vacant cells. -/
theorem from_real (pa : 0 < a) (ab : a ≤ b) (cop : a.Coprime b)
    (area : W*H = n*(a*b)+K) (packable : RealPacks W H a b n) :
    ∃ B : Fin n → Box, Good B W H a b ∧ ∀ select : ℕ → Bool,
    let rows := columns B a b W H select
    let M := marks (rows.map Row.primary)
    let A := encode a b bottom (rows.map Row.primary)
    let D := encode b a bottom (rows.map Row.secondary)
    let R := rows.map (header a b)
    let q := H/(a*b)
    vacancies a b (rows.map Row.primary) = K ∧
    readRows a b R A D = some ((rows.filter Row.marked).map Row.profile) ∧
    (∀ t, recoverOrigins a b t (column B a b H select t) =
      ((firstTiles B b).filter (hit t b),(secondTiles B b).filter (hit t a))) ∧
    integerFields q A + integerFields q D ≤
      4*K + (if q = 0 then 0 else 2*(M+2*K)*(1+q)) ∧
    bits R ≤ M*(H/a) := by
  obtain ⟨B,g⟩ := integer_boxes packable
  refine ⟨B,g,?_⟩
  intro select
  have pb := pa.trans_le ab
  have ok := column_uniform pa pb g select
  have size := column_bound pa pb g select
  have vac := blank_count pa pb g area select
  have counts := pair_fields pa pb ok size
  dsimp only at counts
  rw [vac] at counts
  exact ⟨vac,readRows_correct pa pb cop ok,column_origins pa pb g select,
    counts,orientation_count pa ab size⟩

end PalletLoading.Marked
