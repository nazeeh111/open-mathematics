import Direct.OverlapCoins
import Direct.OverlapProducts

/-! A block is charged through terms simultaneously true on its witness.
Color classes are patched independently. A term appearing in several
witnesses can be charged at most once per color, including unchanged terms. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

variable {I J : Type} [DecidableEq I] {P : J → Finset I} {v : J → Input I}
  {C : Finset J} {f : Fn I} {x : Input I} {T : Finset (Finset I)}
  {B : Finset I} {w t : ℕ}

def host (T : Finset (Finset I)) (i : I) : Finset I :=
  if h : ∃ B ∈ T, i ∈ B then h.choose else ∅

theorem host_eq (dis : (T : Set (Finset I)).Pairwise Disjoint) (mem : B ∈ T)
    {i : I} (hi : i ∈ B) : host T i = B := by
  have ex : ∃ B ∈ T, i ∈ B := ⟨B,mem,hi⟩
  rw [host,dif_pos ex]
  by_contra ne
  exact disjoint_left.mp (dis ex.choose_spec.1 mem ne) ex.choose_spec.2 hi

def rivals (T : Finset (Finset I)) (B Q : Finset I) :=
  ((Q \ B).image (host T)).erase B

theorem budget_rivals (T : Finset (Finset I)) (B Q : Finset I) :
    (Q ∩ B).card + (rivals T B Q).card ≤ Q.card := by
  have eq : Q \ (Q ∩ B) = Q \ B := by ext i; simp
  have size := size_left (show Q ∩ B ⊆ Q from inter_subset_left)
  rw [eq,add_comm] at size
  exact (Nat.add_le_add_left ((card_le_card (erase_subset _ _)).trans card_image_le)
    _).trans size.le

def patch (T : Finset (Finset I)) (x : Input I) (y : Finset I → Input I)
    (c : Finset I → Fin w) (u : Fin w) : Input I :=
  fun i => if c (host T i) = u then y (host T i) i else x i

theorem preserved (dis : (T : Set (Finset I)).Pairwise Disjoint) (mem : B ∈ T)
    {y : Finset I → Input I} (off : ∀ i ∉ B, y B i = x i)
    {c : Finset I → Fin w} {j : J} (h : truth P v j (y B))
    (clean : solo c B (rivals T B (P j))) :
    truth P v j (patch T x y c (c B)) := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  by_cases e : host T i = B
  · simp [patch,e]
  have n : i ∉ B := fun a => e (host_eq dis mem a)
  have diff := clean (host T i)
    (mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,n⟩)⟩)
  simp [patch,diff,off i n]

theorem unique_credit (dis : (T : Set (Finset I)).Pairwise Disjoint)
    {A B Q : Finset I} (mem : A ∈ T) (bt : B ∈ T) (hit : (Q ∩ A).Nonempty)
    {c : Finset I → Fin w} (eq : c A = c B)
    (clean : solo c B (rivals T B Q)) : A = B := by
  by_contra ne
  obtain ⟨i,hi⟩ := hit
  obtain ⟨q,a⟩ := mem_inter.mp hi
  have out : i ∉ B := by
    intro b
    exact disjoint_left.mp (dis mem bt ne) a b
  apply clean A _ eq
  exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨i,mem_sdiff.mpr ⟨q,out⟩,host_eq dis mem a⟩⟩

theorem one_color {q : ℕ} {E : Finset I → Finset J} {y : Finset I → Input I}
    (h : Model w t P v C f) (dis : (T : Set (Finset I)).Pairwise Disjoint)
    (off : ∀ B ∈ T, ∀ i ∉ B, y B i = x i)
    (keep : ∀ B ∈ T, ∀ j ∈ E B,
      j ∈ active P v C (y B) ∧ (P j ∩ B).Nonempty)
    (c : Finset I → Fin q) (u : Fin q) :
    (∑ B ∈ T.filter (fun B => c B = u),
      ((E B).filter fun j => solo c B (rivals T B (P j))).card) ≤ t := by
  let good := fun B => (E B).filter fun j => solo c B (rivals T B (P j))
  let L := T.filter (fun B => c B = u)
  have sep : (L : Set (Finset I)).Pairwise (fun A B => Disjoint (good A) (good B)) := by
    intro A a B b ne
    obtain ⟨ma,ca⟩ := mem_filter.mp a
    obtain ⟨mb,cb⟩ := mem_filter.mp b
    apply disjoint_left.mpr
    intro j ja jb
    exact ne (unique_credit dis ma mb (keep _ ma j (mem_filter.mp ja).1).2
      (ca.trans cb.symm) (mem_filter.mp jb).2)
  have sub : L.biUnion good ⊆ active P v C (patch T x y c u) := by
    intro j hj
    obtain ⟨B,hb,hj⟩ := mem_biUnion.mp hj
    obtain ⟨mem,eq⟩ := mem_filter.mp hb
    obtain ⟨inE,clean⟩ := mem_filter.mp hj
    obtain ⟨jc,on⟩ := mem_filter.mp (keep B mem j inE).1
    rw [← eq]
    exact mem_filter.mpr ⟨jc,preserved dis mem (off _ mem) on clean⟩
  have bound := (card_le_card sub).trans (h.overlap _)
  rw [card_biUnion sep] at bound
  exact bound

variable [Fintype I]

theorem Model.scaled (h : Model w t P v C f) (q a b : ℕ) (pos : 0 < q)
    (rate : ∀ (B : Finset I) (R : Finset (Finset I)) r,
      B ∉ R → r + R.card ≤ w → (r*a) * Fintype.card (Finset I → Fin q) ≤
        (univ.filter fun c : Finset I → Fin q => solo c B R).card * b)
    (dis : (T : Set (Finset I)).Pairwise Disjoint)
    (live : ∀ B ∈ T, delta B f x = true) :
    (∑ B ∈ T, B.card)*a ≤ t*q*b := by
  have witness : ∀ B : Finset I, ∃ y, B ∈ T →
      (∀ i ∉ B, y i = x i) ∧ B ⊆ (active P v C y).biUnion P := by
    intro B
    by_cases m : B ∈ T
    · obtain ⟨y,a,b⟩ := h.realize (live B m)
      exact ⟨y,fun _ => ⟨a,b⟩⟩
    exact ⟨x,fun e => False.elim (m e)⟩
  choose y why using witness
  let E := fun B => (active P v C (y B)).filter fun j => (P j ∩ B).Nonempty
  let gain := fun B j => (P j ∩ B).card
  let R := fun B j => rivals T B (P j)
  have charge : ∀ B ∈ T, B.card ≤ ∑ j ∈ E B, gain B j := by
    intro B m
    have sub : B ⊆ (E B).biUnion (fun j => P j ∩ B) := by
      intro i hi
      obtain ⟨j,hj,p⟩ := mem_biUnion.mp ((why _ m).2 hi)
      have ij := mem_inter.mpr ⟨p,hi⟩
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,i,ij⟩,ij⟩
    exact (card_le_card sub).trans card_biUnion_le
  refine (Nat.mul_le_mul_right a (sum_le_sum charge)).trans
    (sum_credits (w := w) gain R (t*q) q a b pos rate ?_ ?_ ?_)
  · intro B m j hj
    simp [R,rivals]
  · intro B m j hj
    have ok : j ∈ C := (mem_filter.mp (mem_filter.mp hj).1).1
    exact (budget_rivals T B (P j)).trans (h.width j ok)
  intro c
  let g := fun B => ((E B).filter fun j => solo c B (R B j)).card
  have byColor (u : Fin q) : (∑ B ∈ T.filter (fun B => c B = u), g B) ≤ t :=
    one_color (E := E) (y := y) (x := x) h dis (fun B m => (why _ m).1)
      (fun _ _ _ hj => mem_filter.mp hj) c u
  calc
    (∑ B ∈ T, g B) = ∑ B ∈ T, ∑ u : Fin q, if c B = u then g B else 0 := by simp
    _ = ∑ u : Fin q, ∑ B ∈ T, if c B = u then g B else 0 := sum_comm
    _ ≤ ∑ _u : Fin q, t := by
      refine sum_le_sum fun u _ => ?_
      rw [← sum_filter]
      exact byColor u
    _ = t*q := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem Model.blocks (h : Model w t P v C f) (pos : 0 < w)
    (dis : (T : Set (Finset I)).Pairwise Disjoint)
    (live : ∀ B ∈ T, delta B f x = true) :
    (∑ B ∈ T, B.card) ≤ t*w*w := by
  have rates : ∀ (B : Finset I) (R : Finset (Finset I)) r,
      B ∉ R → r + R.card ≤ w → (r*1) * Fintype.card (Finset I → Fin w) ≤
        (univ.filter fun c : Finset I → Fin w => solo c B R).card * w := by
    intro B R r o p
    simpa only [mul_one] using count_solo B R o r p
  simpa only [mul_one] using h.scaled w 1 w pos rates dis live

end Direct.Overlap
