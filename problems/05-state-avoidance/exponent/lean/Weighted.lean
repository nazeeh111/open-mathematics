import Frame
namespace Avoidance

variable {S A : Type} [DecidableEq S]
variable {δ : S → A → S} {W R : List S} {q : S} {p : List A}
variable {B : List (List A)} {L D : Nat}

/-- W lists states with their positive integer multiplicities. R lists
    their support. B lists words with their sampling multiplicities. -/
structure Law (δ : S → A → S) (W R : List S) (q : S) (p : List A)
    (B : List (List A)) (L D : Nat) : Prop where
  cover : ∀ x, run δ x p ∈ W
  live : ∀ x ∈ W, x ∈ R
  marked : q ∈ W
  size : 0 < B.length
  denom : 0 < D
  cost : ∀ u ∈ B, List.length u ≤ L
  steady : ∀ v, count B (fun u => pre δ W q (u++v)) = B.length * pre δ W q v
  spread : ∀ v, B.length * pre δ R q v ≤
    D * count B (fun u => test (run δ q (u++v)) q)
  change : ∃ u ∈ B, pre δ W q u ≠ pre δ W q []

private theorem min_word {X : Type} (f : X → Nat) (C : List X) (l : 0 < C.length) :
    ∃ x ∈ C, ∀ y ∈ C, f x ≤ f y := by
  induction C with
  | nil => simp at l
  | cons x xs ih =>
    by_cases h : 0 < xs.length
    · obtain ⟨a,ha,m⟩ := ih h
      by_cases b : f a ≤ f x
      · refine ⟨a,by simp [ha],fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl|e
        · exact b
        exact m _ e
      · refine ⟨x,by simp,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl|e
        · exact Nat.le_refl _
        exact Nat.le_trans (by omega : f x ≤ f a) (m y e)
    · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simp

private theorem force_mean {X : Type} (C : List X) (f hit : X → Nat)
    (N t K j D : Nat) (pos : 0 < C.length) (lt : t < K)
    (mean : count C f = C.length * t)
    (low : ∀ y ∈ C, j ≤ f y)
    (forced : ∀ y ∈ C, hit y = 0 ∨ (hit y = 1 ∧ K ≤ f y))
    (touch : C.length * N ≤ D * count C hit) :
    j ≤ t ∧ (D+N)*(K-t) ≤ D*(K-j) := by
  have small : j ≤ t := by
    have c : count C (fun _ => j) ≤ count C f := count_le low
    rw [count_const,mean] at c
    exact Nat.le_of_mul_le_mul_left c pos
  have i : count C (fun y => j + (K-t)*hit y) ≤ count C f := by
    apply count_le
    intro y hy
    have := low y hy
    rcases forced _ hy with h|⟨h,g⟩
    · rw [h,Nat.mul_zero]; omega
    · rw [h,Nat.mul_one]; omega
  rw [count_add C (fun _ => j) (fun y => (K-t)*hit y),count_const,count_mul,mean] at i
  have a : (K-t) * count C hit ≤ C.length * (t-j) := by
    rw [Nat.mul_sub]; omega
  have e := Nat.le_trans (Nat.mul_le_mul_left (K-t) touch)
    (by rw [Nat.mul_left_comm (K-t) D]; exact Nat.mul_le_mul_left D a)
  rw [Nat.mul_left_comm (K-t) C.length, Nat.mul_left_comm D C.length] at e
  have i' := Nat.le_of_mul_le_mul_left e pos
  have h : K-j = (K-t)+(t-j) := by omega
  rw [h,Nat.mul_add,Nat.add_mul,Nat.mul_comm N (K-t)]
  exact ⟨small,Nat.add_le_add (Nat.le_refl _) i'⟩

namespace Law
variable (F : Law δ W R q p B L D)
include F

theorem start : ∃ v : List A, v.length ≤ L ∧ pre δ W q v < pre δ W q [] := by
  obtain ⟨v,hv,m⟩ := min_word (pre δ W q) B F.size
  refine ⟨v,F.cost _ hv,Nat.lt_of_not_ge fun no => ?_⟩
  have le (u : List A) (hu : u ∈ B) : pre δ W q [] ≤ pre δ W q u :=
    Nat.le_trans no (m u hu)
  have eq : count B (fun _ => pre δ W q []) = count B (pre δ W q) := by
    rw [count_const]
    simpa only [List.append_nil] using (F.steady []).symm
  obtain ⟨u,hu,d⟩ := F.change
  exact d (count_tight (f:=fun _ => pre δ W q []) (g:=pre δ W q) le eq _ hu).symm

theorem drift (v : List A) (pos : 0 < pre δ W q v) (lt : pre δ W q v < pre δ W q []) :
    ∃ u ∈ B, pre δ W q (u++v) < pre δ W q v ∧
      (D+pre δ R q v) * (pre δ W q [] - pre δ W q v) ≤
        D * (pre δ W q [] - pre δ W q (u++v)) := by
  let f := fun u => pre δ W q (u++v)
  let hit := fun u => test (run δ q (u++v)) q
  obtain ⟨u,hu,hmin⟩ := min_word f B F.size
  have forced : ∀ z ∈ B, hit z = 0 ∨ (hit z = 1 ∧ pre δ W q [] ≤ f z) := by
    intro z _
    by_cases h : run δ q (z++v) = q
    · refine Or.inr ⟨if_pos h,?_⟩
      apply count_le
      intro x _
      by_cases e : x = q
      · subst x; rw [h]; exact Nat.le_refl _
      · change test x q ≤ test _ q
        rw [show test x q = 0 from if_neg e]
        exact Nat.zero_le _
    · exact Or.inl (if_neg h)
  have live : 0 < pre δ R q v := by
    apply Nat.pos_of_ne_zero
    intro h
    have e : pre δ W q v = 0 := (pre_zero ..).mpr fun x hx =>
      (pre_zero ..).mp h x (F.live _ hx)
    omega
  obtain ⟨le,gain⟩ := force_mean B f hit (pre δ R q v) _ _ _ D
    F.size lt (F.steady v) hmin forced (F.spread v)
  refine ⟨u,hu,?_,gain⟩
  change f u < _
  have z := Nat.mul_pos live (show 0 < pre δ W q [] - pre δ W q v by omega)
  rw [Nat.add_mul] at gain
  exact Nat.lt_of_not_ge fun h => by
    have := Nat.mul_le_mul_left D (Nat.sub_le_sub_left h (pre δ W q []))
    omega


/-- A finite cost bound using any list of possible masses at small sizes.
    A power inequality gives the finite form of the logarithmic bound. -/
theorem upper (h a : Nat) (values : List Nat)
    (small : ∀ v, 0 < pre δ W q v → pre δ W q v < pre δ W q [] →
      pre δ R q v < h → pre δ W q v ∈ values)
    (cap : pre δ W q [] * D^(a+1) < (D+h)^(a+1)) :
    ∃ w : List A, w.length ≤ p.length + (1+a+values.length)*L ∧ ∀ x, run δ x w ≠ q := by
  let M := pre δ W q
  let K := M []
  have endgame : ∀ m (v : List A), M v = m → m < K →
      ∀ (b : Nat) (V : List Nat),
      (∀ t, t ∈ values → t ≤ m → t ∈ V) →
      K * D^(b+1) < (D+h)^(b+1)*(K-m) →
      ∃ z : List A, z.length ≤ v.length + (b+V.length)*L ∧ M z = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v eq lt b V incl bound
      by_cases e : m = 0
      · exact ⟨v,by omega,eq.trans e⟩
      have pos : 0 < M v := by omega
      obtain ⟨u,hu,less,mult⟩ := F.drift v pos (by change M v < K; omega)
      let m' := M (u++v)
      have step : m' < m := Nat.lt_of_lt_of_eq less eq
      have next : m' < K := by omega
      have len := F.cost u hu
      by_cases big : h ≤ pre δ R q v
      · have jump : (D+h)*(K-m) ≤ D*(K-m') := by
          rw [← eq]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _) big)) mult
        have main := Nat.lt_of_lt_of_le bound (by
          rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.mul_le_mul_left ((D+h)^b) jump)
        rw [Nat.pow_succ, ← Nat.mul_assoc K, Nat.mul_left_comm ((D+h)^b) D,
          Nat.mul_comm D, Nat.mul_assoc] at main
        have reduced : K * D^b < (D+h)^b * (K-m') := by
          apply Nat.lt_of_not_ge
          intro no
          have c := Nat.mul_le_mul_right D no
          rw [Nat.mul_assoc K] at c
          omega
        cases b with
        | zero => simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at reduced; omega
        | succ b =>
          obtain ⟨z,lz,mz⟩ := ih m' step (u++v) rfl next b V
            (fun t ht ty => incl _ ht (by omega)) reduced
          refine ⟨z,?_,mz⟩
          rw [List.length_append] at lz
          rw [Nat.succ_add,Nat.succ_mul]
          omega
      · have mem : m ∈ V := by
          apply incl _ _ (Nat.le_refl _)
          rw [← eq]
          exact small _ pos (by change M v < K; omega) (by omega)
        have incl' : ∀ t, t ∈ values → t ≤ m' → t ∈ V.erase m := by
          intro t ht ty
          exact (List.mem_erase_of_ne (by omega : t ≠ m)).mpr (incl _ ht (by omega))
        obtain ⟨z,lz,mz⟩ := ih m' step (u++v) rfl next b (V.erase m) incl'
          (Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_left _ (by omega)))
        refine ⟨z,?_,mz⟩
        rw [List.length_append] at lz
        have pV := List.length_pos_of_mem mem
        have same : b+V.length = (b+(V.erase m).length)+1 := by
          rw [List.length_erase_of_mem mem]; omega
        rw [same,Nat.add_one_mul]
        omega
  obtain ⟨v,lv,hv⟩ := F.start
  have hK : M v < K := hv
  obtain ⟨z,lz,mz⟩ := endgame (M v) v rfl hK a values (fun _ ht _ => ht)
    (Nat.lt_of_lt_of_le cap (by
      have z := Nat.mul_le_mul_left ((D+h)^(a+1)) (show 1 ≤ K - M v by omega)
      rw [Nat.mul_one] at z
      exact z))
  refine ⟨p++z,?_,fun x => ?_⟩
  · rw [List.length_append, Nat.add_assoc 1, Nat.add_mul, Nat.one_mul]
    omega
  · rw [run_app]; exact (pre_zero ..).mp mz _ (F.cover x)

end Law
end Avoidance
