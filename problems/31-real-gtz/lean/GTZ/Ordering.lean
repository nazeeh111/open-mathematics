import GTZ.Motions
import GTZ.Transport

/-!
Reduction to the ordered nine-entry box. The finite group need not be
enumerated to take successive maxima. Each coordinate of an orbit point
is one of forty signed values.
-/
noncomputable section
namespace GTZ
open Motion

def LexBest (p : Vector20) : List Index → (Motion → Prop) → Motion → Prop
  | [], _, _ => True
  | i :: l, P, m =>
      (∀ n, P n → n.act p i ≤ m.act p i) ∧
      LexBest p l (fun n => P n ∧ n.act p i = m.act p i) m

private theorem bestAt (p : Vector20) (i : Index) (P : Motion → Prop) (ex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, P n → n.act p i ≤ m.act p i :=
  letI := Classical.propDecidable
  let val := fun z : Index × Bool => if z.2 then -p z.1 else p z.1
  have repr : ∀ n : Motion, ∃ z, val z = n.act p i :=
    fun n => (abs_eq_abs.mp (n.magnitude p i)).elim
      (fun e => ⟨(n.e i,false),by simpa [val] using e.symm⟩) (fun e => ⟨(n.e i,true),by simpa [val] using e.symm⟩)
  let T := Finset.univ.filter fun z => ∃ n, P n ∧ val z = n.act p i
  have mem : ∀ n, P n → ∃ z ∈ T, val z = n.act p i :=
    fun n hn => (repr n).elim fun z hz =>
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,hn,hz⟩,hz⟩
  have ne : T.Nonempty := ex.elim fun n hn =>
    (mem n hn).elim fun z hz => ⟨z,hz.1⟩
  (Finset.exists_max_image T val ne).elim fun z hz =>
    (Finset.mem_filter.mp hz.1).2.elim fun m hm =>
      ⟨m,hm.1,fun n hn => (mem n hn).elim fun y hy =>
        hy.2.ge.trans ((hz.2 y hy.1).trans hm.2.le)⟩

private theorem findBest (p : Vector20) :
    ∀ (l : List Index) (P : Motion → Prop), (∃ n, P n) → ∃ m, P m ∧ LexBest p l P m
  | [], _, ex => ex.elim fun n hn => ⟨n,hn,True.intro⟩
  | i :: l, P, ex =>
    (bestAt p i P ex).elim fun a ha =>
      (findBest p l (fun n => P n ∧ n.act p i = a.act p i) ⟨a,ha.1,rfl⟩).elim fun m hm =>
        ⟨m,hm.1.1,fun n hn => (ha.2 n hn).trans hm.1.2.ge, by
          have ht := hm.2
          rw [← hm.1.2] at ht
          exact ht⟩

def Dominates (p : Vector20) : Prop :=
  |p 1| ≤ p 1 ∧ |p 2| ≤ p 1 ∧ |p 3| ≤ p 1 ∧
  |p 4| ≤ p 1 ∧ |p 5| ≤ p 1 ∧ |p 6| ≤ p 1 ∧
  |p 7| ≤ p 1 ∧ |p 8| ≤ p 1 ∧ |p 9| ≤ p 1

structure OrderedBox (p : Vector20) : Prop where
  lower : (74:ℝ)/100 ≤ p 1
  largest : Dominates p
  upper_row : p 3 ≤ p 2
  row_sign : 0 ≤ p 3
  orient : p 4 ≤ p 2
  left_col : p 7 ≤ p 4
  col_sign : 0 ≤ p 7

theorem dominate_of_max {p : Vector20} (h : ∀ m : Motion, m.act p 1 ≤ p 1) :
    Dominates p :=
  have cap : ∀ m : Motion, |m.act p 1| ≤ p 1 :=
    fun m => abs_le.mpr ⟨neg_le.mp (h (m.thenDo minusRow)),h m⟩
  ⟨cap refl, cap col12, cap col13,
   cap row12, cap (row12.thenDo col12), cap (row12.thenDo col13),
   cap row13, cap (row13.thenDo col12), cap (row13.thenDo col13)⟩

private theorem scalar_lower {A B d t w : ℝ} (hs : A ≤ 9*w) (hb : 0 ≤ B)
    (hd : d ≤ 1) (h : 125*t - 25*A + 5*B - d ≤ 0 ∨ 10*t ≤ A ∧ 25*t ≤ B)
    (hi : t = 1) : 124 ≤ 225*w :=
  h.elim (fun h' => by linarith only [hs,hb,hd,h',hi])
    (fun h' => by linarith only [hs,h'.1,hi])

theorem lower_bound {p : Vector20} (hc : Coordinates p) (box : ∀ i, |p i| ≤ 1)
    (hf : Filters (fun i => p i ^ 2)) (h : Dominates p) : (74:ℝ)/100 ≤ p 1 :=
  have h0 : 0 ≤ p 1 := (abs_nonneg _).trans h.1
  have aux : ∀ x : ℝ, |x| ≤ p 1 → x^2 ≤ p 1 ^ 2 :=
    fun _ hx => sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hs : nearSum (fun i => p i ^ 2) 0 ≤ 9 * p 1 ^ 2 :=
    have a := h.2.2.2
    have b := a.2.2.2
    calc
      _ = p 1^2 + p 2^2 + p 3^2 + (p 4^2 + p 5^2 + p 6^2) +
          (p 7^2 + p 8^2 + p 9^2) := by
        simp only [nearSum, Fin.sum_univ_three]
        rfl
      _ ≤ _ := by
        linarith only [aux _ h.2.1, aux _ h.2.2.1, aux _ a.1,
            aux _ a.2.1, aux _ a.2.2.1, aux _ b.1, aux _ b.2.1, aux _ b.2.2]
  have hb : 0 ≤ nearSum (fun i => p i ^ 2) (opp 0) :=
    Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (p (step (opp 0) i j))
  have hd : p (opp 0)^2 ≤ 1 :=
    (sq_le_sq.mpr ((box (opp 0)).trans (le_abs_self (1:ℝ)))).trans (one_pow _).le
  have hi : p 0^2 = 1 := by rw [hc.one,one_pow]
  have hv : 124 ≤ 225 * p 1 ^ 2 := scalar_lower hs hb hd (hf 0) hi
  by nlinarith only [hv,h0]

theorem ordered_orbit {p : Vector20} (hc : Coordinates p) (hb : ∀ i, |p i| ≤ 1)
    (hf : Filters (fun i => p i ^ 2)) :
    ∃ m : Motion, OrderedBox (m.act p) :=
  (findBest p [1,2,3,4,7] (fun _ => True) ⟨refl,True.intro⟩).elim fun m hm =>
    have first := hm.2.1
    have second := hm.2.2.1
    have third := hm.2.2.2.1
    have fourth := hm.2.2.2.2.1
    have fifth := hm.2.2.2.2.2.1
    have dom := dominate_of_max (p := m.act p)
      (fun n => first (m.thenDo n) True.intro)
    have box : ∀ i, |m.act p i| ≤ 1 :=
      fun i => (m.magnitude p i).le.trans (hb _)
    have pass : Filters (fun i => m.act p i ^ 2) :=
      perm_filters m.coeff (fun i =>
        (sq_abs _).symm.trans ((congrArg (fun x : ℝ => x^2) (m.magnitude p i)).trans
          (sq_abs _))) hf
    have h3 : -m.act p 3 ≤ m.act p 3 :=
      third (m.thenDo negCol3) ⟨⟨True.intro,rfl⟩,rfl⟩
    have h7 : -m.act p 7 ≤ m.act p 7 :=
      fifth (m.thenDo negRow3) ⟨⟨⟨⟨True.intro,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    ⟨m,lower_bound (m.valid p hc) box pass dom,dom,
      second (m.thenDo col23) ⟨True.intro,rfl⟩,by linarith only [h3],
      second (m.thenDo turn) ⟨True.intro,rfl⟩,
      fourth (m.thenDo row23) ⟨⟨⟨True.intro,rfl⟩,rfl⟩,rfl⟩,by linarith only [h7]⟩

end GTZ
