import Direct.FairOracle

/-!
A fixed layout for any number of edges and blocks. It uses each
position once and does not depend on the answers. Blocks differ
in size by at most one.
-/
namespace Direct.Omission
set_option maxHeartbeats 1800000

variable {I : Type}

def extra (d : ℕ) := if d = 0 then 0 else 1

def arrange (b : ℕ) : ℕ → ℕ → ℕ → List I → Layout I
  | 0, _, _, _ => []
  | m+1, d, s, data =>
    let n := b + extra d
    (s,data.take n) :: arrange b m (d-1) (s+1) (data.drop n)

theorem arranged (m d s b : ℕ) (data : List I)
    (h : d ≤ m) (e : data.length = m*b+d) :
    let l := arrange b m d s data
    l.length = m ∧ l.flatMap Prod.snd = data ∧ size l = data.length ∧
      ∀ i < m, ∃ p ∈ l, p.1 = s+i ∧ b ≤ p.2.length ∧ p.2.length ≤ b+1 := by
  induction m generalizing d s data with
  | zero =>
    have he : data.length = 0 := by rw [e]; omega
    rw [List.length_eq_zero_iff.mp he]
    simp [arrange,size]
  | succ m ih =>
    let n := b+extra d
    have nle : n ≤ data.length := by
      rw [e,add_mul,one_mul]
      unfold n extra
      split <;> omega
    have take : (data.take n).length = n := by rw [List.length_take,min_eq_left nle]
    have drop : (data.drop n).length = m*b+(d-1) := by
      rw [List.length_drop,e,add_mul,one_mul]
      unfold n extra
      split <;> omega
    obtain ⟨len,seq,sz,indexed⟩ := ih (d-1) (s+1) (data.drop n) (by omega) drop
    let tail := arrange b m (d-1) (s+1) (data.drop n)
    change ((s,data.take n)::tail).length = _ ∧
      ((s,data.take n)::tail).flatMap Prod.snd = _ ∧
      size ((s,data.take n)::tail) = _ ∧ _
    refine ⟨by rw [List.length_cons]; exact congrArg Nat.succ len,?_,?_,?_⟩
    · rw [List.flatMap_cons]
      change data.take n ++ tail.flatMap Prod.snd = data
      rw [show tail.flatMap Prod.snd = data.drop n from seq]
      exact List.take_append_drop _ _
    · change (data.take n).length + size tail = _
      rw [take,show size tail = (data.drop n).length from sz,List.length_drop]
      omega
    intro i hi
    cases i with
    | zero =>
      refine ⟨(s,data.take n),List.mem_cons_self,by simp,?_,?_⟩ <;>
        simp only [take] <;> unfold n extra <;> split <;> omega
    | succ i =>
      obtain ⟨a,mem,eq,lo,up⟩ := indexed i (by omega)
      exact ⟨a,List.mem_cons_of_mem _ mem,by omega,lo,up⟩

def rows (N M : ℕ) : Layout (Fin N) :=
  arrange (N/M) M (N%M) 0 (List.ofFn id)

theorem rows_spec (N M : ℕ) (hm : 0 < M) :
    (rows N M).length = M ∧ (rows N M).flatMap Prod.snd = List.ofFn id ∧
    size (rows N M) = N ∧
    ∀ i < M, ∃ a ∈ rows N M,
      a.1 = i ∧ N/M ≤ a.2.length ∧ a.2.length ≤ N/M+1 := by
  have h := arranged (I := Fin N) M (N%M) 0 (N/M) (List.ofFn id)
    (Nat.mod_lt _ hm).le (by rw [List.length_ofFn,Nat.div_add_mod])
  simpa only [List.length_ofFn,zero_add,rows] using h

theorem paid {N M i : ℕ} (ha : i < M) (large : 2*M^3 ≤ N) :
    4*M*charge i (rows N M) + N ≤ 2*M*N := by
  obtain ⟨len,_,sz,idx⟩ := rows_spec N M (by omega)
  obtain ⟨a,mem,eq,lo,_⟩ := idx i ha
  have he : N ≤ M*(a.2.length+1) := by
    have e := Nat.div_add_mod N M
    have m := Nat.mod_lt N (show 0 < M by omega)
    have w := Nat.mul_le_mul_left M lo
    rw [mul_add,mul_one]
    omega
  have z := budget (rows N M) (by rwa [len,sz]) a mem
    (by rwa [len,eq]) (by rwa [len,sz])
  rwa [len,eq,sz] at z

theorem word_empty (l : List Bool) (b : Bool) : word b l = [] ↔ true ∉ l := by
  induction l generalizing b with
  | nil => simp [word]
  | cons a l ih => cases a <;> simp [word,ih]

theorem empty_iff {N M : ℕ} (hm : 0 < M) (y : Fin N → Bool) :
    empty (fill (rows N M) y) ↔ ∀ i, y i = false := by
  constructor
  · intro h i
    have z : i ∈ (rows N M).flatMap Prod.snd := by
      rw [(rows_spec N M hm).2.1]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨a,ma,mi⟩ := List.mem_flatMap.mp z
    have q := h (a.1,a.2.map y) (List.mem_map.mpr ⟨a,ma,rfl⟩)
    have t := (word_empty (a.2.map y) true).mp q
    cases e : y i
    · rfl
    exact (t (List.mem_map.mpr ⟨i,mi,e⟩)).elim
  intro h a ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  apply (word_empty (z.2.map y) true).mpr
  intro hv
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hv
  exact Bool.false_ne_true ((h i).symm.trans hi)

end Direct.Omission
