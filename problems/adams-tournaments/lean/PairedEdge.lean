import Std
namespace Adam.PairedEdge

variable {V I : Type}

def total (f : V → Int) (vs : List V) : Int := (vs.map f).sum
def internal (K : V → V → Int) (a b : List V) := total (fun i => total (K i) b) a
def score (K : V → V → Int) (vs : List V) (i : V) :=
  total (fun j => K i j + K j i) vs

private theorem add (f g : V → Int) (vs : List V) :
    total (fun i => f i + g i) vs = total f vs + total g vs := by
  induction vs with
  | nil => rfl
  | cons i t ih => simp [total] at *; omega

private theorem append (f : V → Int) (a b : List V) :
    total f (a++b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons i t ih => simp [total] at *; omega

private theorem transpose (K : V → V → Int) (a b : List V) :
    internal (fun i j => K j i) a b = internal K b a := by
  induction a with
  | nil =>
    change 0 = total (fun _ => 0) b
    induction b with
    | nil => rfl
    | cons i t ih => simpa [total] using ih
  | cons i t ih =>
    change total (fun j => K j i) b + internal (fun i j => K j i) t b =
      total (fun j => K j i + total (K j) t) b
    rw [add,ih]; rfl

private theorem row_score (K : V → V → Int) (a vs : List V) :
    total (score K vs) a = internal K a vs + internal K vs a := by
  unfold score
  have h : (fun i => total (fun j => K i j + K j i) vs) =
      (fun i => total (K i) vs + total (fun j => K j i) vs) := by
    funext i; exact add _ _ _
  rw [h]
  rw [add, ← transpose K a vs]
  rfl

private theorem right_append (K : V → V → Int) (u a b : List V) :
    internal K u (a++b) = internal K u a + internal K u b := by
  unfold internal
  have h : (fun i => total (K i) (a++b)) =
      (fun i => total (K i) a + total (K i) b) := by
    funext i; exact append _ _ _
  rw [h]
  exact add _ _ _

theorem partition (K : V → V → Int) (x y : List V) :
    2*(internal K x x - internal K y y) =
    total (score K (x++y)) x - total (score K (x++y)) y := by
  rw [row_score,row_score,right_append,right_append]
  have left (u : List V) : internal K (x++y) u = internal K x u + internal K y u :=
    append _ x y
  rw [left,left]
  omega

private theorem permSum {a b : List Int} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons i h ih => simp [ih]
  | swap i j t => simp; omega
  | trans p q hp hq => exact hp.trans hq

-- Either automorphisms or converse isomorphisms preserve the doubled score.
theorem score_symm (K : V → V → Int) (vs : List V) (f : V → V)
    (perm : (vs.map f).Perm vs) (i : V)
    (sym : (∀ j ∈ vs, K (f i) (f j) = K i j ∧ K (f j) (f i) = K j i) ∨
      (∀ j ∈ vs, K (f i) (f j) = K j i ∧ K (f j) (f i) = K i j)) :
    score K vs (f i) = score K vs i := by
  unfold score total
  rw [← permSum (perm.map (fun j => K (f i) j + K j (f i)))]
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rcases sym with h | h <;> obtain ⟨h1,h2⟩ := h j hj <;> simp [Function.comp_def,h1,h2,Int.add_comm]

def vertices (ids : List I) (first second : I → V) (w : V) :=
  ids.map first ++ (ids.map second ++ [w])

theorem matched (K : V → V → Int) (ids : List I) (first second : I → V) (w : V)
    (sym : ∀ i ∈ ids, ∃ f : V → V,
      ((vertices ids first second w).map f).Perm (vertices ids first second w) ∧
      f (first i) = second i ∧
      ((∀ j ∈ vertices ids first second w,
        K (f (first i)) (f j) = K (first i) j ∧ K (f j) (f (first i)) = K j (first i)) ∨
       (∀ j ∈ vertices ids first second w,
        K (f (first i)) (f j) = K j (first i) ∧ K (f j) (f (first i)) = K (first i) j))) :
    2*(internal K (ids.map first) (ids.map first) -
      internal K (ids.map second ++ [w]) (ids.map second ++ [w])) =
        -score K (vertices ids first second w) w := by
  rw [partition]
  change total (score K (vertices ids first second w)) (ids.map first) -
    total (score K (vertices ids first second w)) (ids.map second ++ [w]) = _
  rw [append]
  have eq : total (score K (vertices ids first second w)) (ids.map first) =
      total (score K (vertices ids first second w)) (ids.map second) := by
    unfold total
    rw [List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    obtain ⟨f, perm, h, ok⟩ := sym i hi
    simpa [Function.comp_def,h] using (score_symm K _ f perm (first i) ok).symm
  rw [eq]
  simp [total]; omega

-- A single path starting or ending at w suffices for positive doubled score.
theorem positive_score (K : V → V → Int) (vs : List V) (w : V)
    (nonneg : ∀ i j, 0 ≤ K i j)
    (witness : ∃ j ∈ vs, 0 < K w j ∨ 0 < K j w) : 0 < score K vs w := by
  have bound (us : List V) : 0 ≤ score K us w := by
    induction us with
    | nil => simp [score,total]
    | cons u t ih =>
      change 0 ≤ (K w u + K u w) + score K t w
      have := nonneg u w; have := nonneg w u; omega
  induction vs with
  | nil => simp at witness
  | cons u t ih =>
    change 0 < (K w u + K u w) + score K t w
    have := nonneg w u; have := nonneg u w; have := bound t
    obtain ⟨j,mem,pos⟩ := witness
    rcases List.mem_cons.mp mem with h | h
    · subst j; omega
    · have ht := ih ⟨j,h,pos⟩; omega

#print axioms positive_score
#print axioms partition
#print axioms score_symm
#print axioms matched
end Adam.PairedEdge
