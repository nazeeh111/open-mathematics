import Templates

/-! Fill a row's free positions from left to right, then append the
remaining continuation. The same continuation length is used for rows
with the same number of holes. -/
namespace Seven.Template
set_option maxHeartbeats 1800000

def fill : Row → Word → Word
  | [], s => s
  | some i :: u, s => i :: fill u s
  | none :: u, s => s.headD 0 :: fill u s.tail

theorem fill_length {u : Row} {n : Nat} {x : Word}
    (hx : x.length = n + free u) : (fill u x).length = u.length + n := by
  induction u generalizing x with
  | nil => simpa [fill,free] using hx
  | cons k u ih =>
    cases k with
    | none =>
      simp only [free] at hx
      have h : x.tail.length = n + free u := by rw [List.length_tail]; omega
      rw [fill,List.length_cons,List.length_cons,ih h]
      omega
    | some t =>
      rw [fill,List.length_cons,List.length_cons,ih hx]
      omega

theorem same_fill {u : Row} {x y : Word}
    (hx : free u ≤ x.length) (hy : free u ≤ y.length)
    (h : Close (fill u x) (fill u y)) : Close x y := by
  induction u generalizing x y with
  | nil => exact h
  | cons k u ih =>
    cases k with
    | some t => exact ih hx hy h.2
    | none =>
      cases x with
      | nil => simp [free] at hx
      | cons a x =>
        cases y with
        | nil => simp [free] at hy
        | cons b y =>
          simp only [List.length_cons,free,Nat.succ_le_succ_iff] at hx hy
          exact ⟨h.1,ih hx hy h.2⟩

theorem different_fill {u v : Row} {x y : Word} (len : u.length = v.length)
    (h : Close (fill u x) (fill v y)) : touch u v := by
  induction u generalizing x y v with
  | nil => cases v <;> simp_all [touch]
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      have hw : u.length = v.length := by simpa using len
      cases a <;> cases b <;> simp only [fill,Close] at h
      · exact ⟨True.intro, ih hw h.2⟩
      · exact ⟨True.intro, ih hw h.2⟩
      · exact ⟨True.intro, ih hw h.2⟩
      · exact ⟨h.1, ih hw h.2⟩

def extend (s : Rows) (n : Nat) (x : Nat → Book) : Book :=
  s.flatMap fun u => (x (n + free u)).map (fill u)

def total (s : Rows) (n : Nat) (f : Nat → Nat) : Nat :=
  (s.map fun u => f (n + free u)).sum

theorem extend_good {s : Rows} {d n : Nat} {x : Nat → Book} (hs : good d s)
    (ok : ∀ u ∈ s, Valid (n + free u) (x (n + free u))) :
    Valid (d + n) (extend s n x) := by
  constructor
  · intro z hz
    obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    rw [fill_length ((ok u hu).1 w hw),hs.1 u hu]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro u hu
      have h := ok u hu
      apply List.pairwise_map.mpr
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij e
      have l := h.1 _ (List.getElem_mem hi)
      have r := h.1 _ (List.getElem_mem hj)
      apply List.pairwise_iff_getElem.mp h.2 i j hi hj hij
      exact same_fill (by rw [l]; omega) (by rw [r]; omega) e
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij u hu v hv e
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      have eq := (hs.1 _ (List.getElem_mem hi)).trans (hs.1 _ (List.getElem_mem hj)).symm
      exact List.pairwise_iff_getElem.mp hs.2 i j hi hj hij (different_fill eq e)

theorem extend_size {s : Rows} {n : Nat} {x : Nat → Book} {f : Nat → Nat}
    (sz : ∀ u ∈ s, (x (n + free u)).length = f (n + free u)) :
    (extend s n x).length = total s n f := by
  induction s with
  | nil => simp [extend,total]
  | cons u s ih =>
    have k := ih (fun v hv => sz _ (List.mem_cons_of_mem u hv))
    change ((x (n + free u)).map (fill u) ++ extend s n x).length =
      f (n + free u) + total s n f
    rw [List.length_append,List.length_map,k,sz u (List.mem_cons_self ..)]

def seedPower (X : Book) : Nat → Book
  | 0 => [[]]
  | n+1 => times X (seedPower X n)

theorem seedPower_ok {X : Book} {b : Nat} (hx : Valid 1 X) (sz : X.length = b) (n : Nat) :
    Valid n (seedPower X n) ∧ (seedPower X n).length = b^n := by
  induction n with
  | zero => simp [seedPower,Valid]
  | succ n ih =>
    rw [seedPower]
    constructor
    · simpa only [Nat.add_comm 1 n] using times_valid hx ih.1
    · rw [times_len,sz,ih.2,Nat.pow_succ,Nat.mul_comm]

theorem construct {X : Book} {b d : Nat} {s : Rows} {f : Nat → Nat}
    (hx : Valid 1 X) (sz : X.length = b)
    (hs : good d s) (short : ∀ u ∈ s, free u < d)
    (base : ∀ n, n < d → f n = b^n)
    (step : ∀ n, f (d+n) = total s n f) (n : Nat) :
    ∃ Y : Book, Valid n Y ∧ Y.length = f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < d
    · rw [base n h]
      exact ⟨seedPower X n,seedPower_ok hx sz n⟩
    obtain ⟨k,rfl⟩ : ∃ k, n=d+k := ⟨n-d, by omega⟩
    have have_each (l : Nat) : ∃ Y : Book, l < d+k → Valid l Y ∧ Y.length=f l := by
      by_cases e : l < d+k
      · obtain ⟨Y,ok⟩ := ih _ e
        exact ⟨Y,fun _ => ok⟩
      · exact ⟨[],fun el => False.elim (e el)⟩
    let x := fun l => Classical.choose (have_each l)
    have spec (u) (hu : u ∈ s) : Valid (k+free u) (x (k+free u)) ∧
        (x (k+free u)).length=f (k+free u) :=
      Classical.choose_spec (have_each _) (by have := short u hu; omega)
    refine ⟨extend s k x, extend_good hs (fun u hu => (spec u hu).1), ?_⟩
    rw [step]
    exact extend_size (fun u hu => (spec u hu).2)

/-- The recurrence has a well-defined value since every continuation is shorter. -/
def population (s : Rows) (d b : Nat) (short : ∀ u ∈ s, free u < d) (n : Nat) : Nat :=
  if n < d then b^n else
    (s.attach.map fun u =>
      population s d b short (n-d+free u.val)).sum
termination_by n
decreasing_by
  have := short u.val u.property
  omega

theorem population_base {s : Rows} {d b : Nat} {short : ∀ u ∈ s, free u < d}
    {n : Nat} (h : n < d) : population s d b short n = b^n := by
  rw [population, ite_eq_left h]

theorem population_step {s : Rows} {d b : Nat} {short : ∀ u ∈ s, free u < d}
    (n : Nat) : population s d b short (d+n) = total s n (population s d b short) := by
  rw [population, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold total
  congr 1
  exact List.attach_map_val (l := s) (f := fun u => population s d b short (n+free u))

end Seven.Template
