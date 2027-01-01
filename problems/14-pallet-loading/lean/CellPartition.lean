import CellConvolution
import CellLine

/-!
Recover an ordered interval partition by peeling the unique piece
covering its first cell. The signed step identity also detects
inverted endpoints, including in an empty partition.
-/
namespace PalletLoading.Cells

def raster (a b : ℕ) : List Piece → ℕ → ℤ
  | [], _ => 0
  | e::s, x => inStrip e.start (width a b e.kind) x + raster a b s x

def Fitted (a b W : ℕ) (s : List Piece) : Prop :=
  ∀ e ∈ s, e.start + width a b e.kind ≤ W

variable {a b W p q : ℕ} {s r : List Piece}

theorem raster_perm (h : List.Perm s r) (a b x : ℕ) :
    raster a b s x = raster a b r x := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [raster,raster,ih]
  | swap => simp only [raster]; omega
  | trans _ _ ij jk => exact ij.trans jk

theorem raster_add (a b x : ℕ) (s r : List Piece) :
    raster a b (s++r) x = raster a b s x + raster a b r x := by
  induction s with
  | nil => simp [raster]
  | cons e s ih => simp only [List.cons_append,raster,ih,add_assoc]

theorem raster_nonneg (a b x : ℕ) (s : List Piece) : 0 ≤ raster a b s x := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih =>
    rw [raster]
    exact add_nonneg (by unfold inStrip; split <;> omega) ih

theorem raster_some {x : ℕ} (h : 0 < raster a b s x) :
    ∃ e ∈ s, e.start ≤ x ∧ x < e.start + width a b e.kind := by
  induction s with
  | nil => exact False.elim (lt_irrefl _ h)
  | cons e s ih =>
    by_cases live : e.start ≤ x ∧ x < e.start + width a b e.kind
    · exact ⟨e,List.mem_cons_self,live⟩
    · rw [raster,inStrip,if_neg live,zero_add] at h
      obtain ⟨u,mem,hu⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ mem,hu⟩

private theorem moveHead (e : Piece) (l r : List Piece) :
    List.Perm (l ++ e::r) (e::(l++r)) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons f s ih => exact (ih.cons f).trans (List.Perm.swap _ _ _)

theorem Line.raster_eq (h : Line a b p q s) (x : ℕ) :
    raster a b s x + tailStep q x = tailStep p x := by
  induction h with
  | nil => simp [raster]
  | cons e tail ih =>
    simp only [raster,strip_diff]
    omega

theorem width_pos (pa : 0 < a) (pb : 0 < b) (t : Bool) : 0 < width a b t := by
  cases t
  · exact pb
  · exact pa

private theorem first_piece (pa : 0 < a) (pb : 0 < b) {e : Piece}
    (fit : e.start + width a b e.kind ≤ W) (active : e.start ≤ p)
    (eqn : ∀ x < W, raster a b (e::s) x + tailStep q x = tailStep p x) :
    e.start = p ∧ e.start + width a b e.kind ≤ q := by
  have positive := width_pos pa pb e.kind
  have outside (i : ℕ) (hi : e.start ≤ i) (hj : i < e.start + width a b e.kind) :
      p ≤ i ∧ i < q := by
    have val := eqn i (by omega)
    have nonneg := raster_nonneg a b i s
    rw [raster,inStrip,if_pos ⟨hi,hj⟩,tailStep,tailStep] at val
    split_ifs at val <;> omega
  have front := outside e.start le_rfl (by omega)
  have back := outside (e.start + width a b e.kind - 1) (by omega) (by omega)
  omega

theorem partition_iff (pa : 0 < a) (pb : 0 < b) (fit : Fitted a b W s)
    (lo : p ≤ W) (hi : q ≤ W) :
    (∀ x < W, raster a b s x + tailStep q x = tailStep p x) ↔
      ∃ t, List.Perm s t ∧ Line a b p q t := by
  constructor
  · intro cells
    generalize hk : s.length = k
    induction k generalizing s p with
    | zero =>
      have e := List.eq_nil_of_length_eq_zero hk
      subst s
      have same : p=q := by
        rcases lt_trichotomy p q with h|h|h
        · have val := cells p (by omega)
          simp [raster,tailStep,Nat.not_le_of_lt h] at val
        · exact h
        · have val := cells q (by omega)
          simp [raster,tailStep,Nat.not_le_of_lt h] at val
      subst p
      exact ⟨[],List.Perm.refl _,.nil _⟩
    | succ k ih =>
      have proper : p < q := by
        cases s with
        | nil => simp at hk
        | cons e t =>
          have stop := fit e List.mem_cons_self
          have pos := width_pos pa pb e.kind
          have val := cells e.start (by omega)
          have positive := raster_nonneg a b e.start t
          rw [raster,inStrip,if_pos ⟨le_rfl,by omega⟩,tailStep,tailStep] at val
          split_ifs at val <;> omega
      have positive : 0 < raster a b s p := by
        have val := cells p (by omega)
        rw [tailStep,if_neg (Nat.not_le_of_lt proper),tailStep,if_pos le_rfl] at val
        omega
      obtain ⟨e,mem,start,_⟩ := raster_some positive
      obtain ⟨l,r,h⟩ := List.mem_iff_append.mp mem
      have perm : s.Perm (e::(l++r)) := by rw [h]; exact moveHead e l r
      have ret (x : ℕ) (hx : x < W) :
          raster a b (e::(l++r)) x + tailStep q x = tailStep p x := by
        rw [←raster_perm perm]
        exact cells x hx
      obtain ⟨atP,stop⟩ := first_piece pa pb (fit e mem) start ret
      have eq' (x : ℕ) (hx : x < W) :
          raster a b (l++r) x + tailStep q x = tailStep (e.start + width a b e.kind) x := by
        have val := ret x hx
        simp only [raster,strip_diff,←atP] at val
        omega
      have rest : Fitted a b W (l++r) :=
        fun f hf => fit f (perm.mem_iff.mpr (List.mem_cons_of_mem _ hf))
      have small : (l++r).length = k := by
        have len := perm.length_eq
        rw [List.length_cons,hk] at len
        omega
      obtain ⟨t,ordered,line⟩ := ih rest (fit e mem) eq' small
      rw [←atP]
      exact ⟨e::t,perm.trans (ordered.cons e),.cons e line⟩
  · rintro ⟨t,h,line⟩ x _
    rw [raster_perm h]
    exact line.raster_eq x

end PalletLoading.Cells
