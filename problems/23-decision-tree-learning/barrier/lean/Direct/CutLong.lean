import Direct.CutPin

/-! Identify all tests used before a depth limit and bound the remaining fraction. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I]

def deep : ℕ → Budget.Tree I → Set (Word I)
  | 0, _ => Set.univ
  | _+1, .leaf _ => ∅
  | d+1, .ask i l u => {x | if x i then x ∈ deep d u else x ∈ deep d l}

theorem shallow_decides (d : ℕ) (t : Budget.Tree I) :
    Core t.read (keys (prune d t)) (deep d t) := by
  induction d generalizing t with
  | zero =>
    intro x h
    exact (h (Set.mem_univ _)).elim
  | succ d ih =>
    cases t with
    | leaf b => exact fun _ _ _ _ => rfl
    | ask i l u =>
      intro x hx y h
      rw [prune,keys] at h
      have e := h i (mem_insert_self ..)
      rw [Budget.Tree.read,Budget.Tree.read,← e]
      cases a : x i with
      | false =>
        have m : x ∉ deep d l := by simpa [deep,a] using hx
        exact ih l x m y (fun j v => h j (mem_insert_of_mem (mem_union_left _ v)))
      | true =>
        have m : x ∉ deep d u := by simpa [deep,a] using hx
        exact ih u x m y (fun j v => h j (mem_insert_of_mem (mem_union_right _ v)))

variable [Fintype I]

theorem deep_next (d : ℕ) (i : I) (l u : Budget.Tree I) (C : Set (Word I)) :
    mass (C ∩ deep (d+1) (.ask i l u)) ≤
    mass (face C i false ∩ deep d l) + mass (face C i true ∩ deep d u) := by
  apply cover_mass
  rintro x ⟨hx,g⟩
  cases e : x i with
  | false => exact Or.inl ⟨⟨hx,e⟩,by simpa [deep,e] using g⟩
  | true => exact Or.inr ⟨⟨hx,e⟩,by simpa [deep,e] using g⟩

theorem long_step {d r x y z k l n : ℕ} (pos : 0 < r)
    (step : z ≤ x+y) (left : 2*k = n) (right : 2*l = n)
    (a : 2^d*x ≤ profile d (r-1)*k) (b : 2^d*y ≤ profile d r*l) :
    2^(d+1)*z ≤ profile (d+1) r * n := by
  simpa only [Nat.mul_zero,Nat.zero_add] using
    (bill pos step left right (e := 0) (d := d)
      (by simpa only [Nat.mul_zero,Nat.zero_add] using a)
      (by simpa only [Nat.mul_zero,Nat.zero_add] using b))

omit [Fintype I] in
theorem erase_only (t : Budget.Tree I) {S : Finset I} {i : I} (u : t.only (· ∈ S))
    (e : t.only (· ≠ i)) : t.only (· ∈ S.erase i) := by
  induction t with
  | leaf b => trivial
  | ask j l v hl hv =>
    rw [Budget.Tree.only] at u e
    exact ⟨mem_erase.mpr ⟨e.1,u.1⟩,hl u.2.1 e.2.1,hv u.2.2 e.2.2⟩

theorem depth_mass (d : ℕ) {r : ℕ} {S : Finset I} {C : Set (Word I)}
    (t : Budget.Tree I) (fr : t.fresh) (u : t.only (· ∈ S)) (h : flat S C) (rank : t.rank ≤ r) :
    2^d * mass (C ∩ deep d t) ≤ profile d r * mass C := by
  induction d generalizing S C t r with
  | zero => simp [profile,deep]
  | succ d ih =>
    cases t with
    | leaf b => simp [deep,mass,points]
    | ask i l v =>
      rw [Budget.Tree.fresh] at fr
      rw [Budget.Tree.only] at u
      rw [Budget.Tree.rank] at rank
      have a := sides l.rank v.rank
      have left : l.only (· ∈ S.erase i) :=
        erase_only l u.2.1 fr.2.2.1
      have right : v.only (· ∈ S.erase i) :=
        erase_only v u.2.2 fr.2.2.2
      have w := deep_next d i l v C
      rcases a.2.2 with m|m
      · exact long_step (r := r) (by omega) w
          (twice h u.1 false) (twice h u.1 true)
          (ih l fr.1 left (stays_flat h) (by omega))
          (ih v fr.2.1 right (stays_flat h) (by omega))
      · rw [Nat.add_comm (mass _) (mass _)] at w
        exact long_step (r := r) (by omega) w
          (twice h u.1 true) (twice h u.1 false)
          (ih v fr.2.1 right (stays_flat h) (by omega))
          (ih l fr.1 left (stays_flat h) (by omega))

theorem total_deep (d r : ℕ) (t : Budget.Tree I) (fr : t.fresh) (rank : t.rank ≤ r) :
    2^d * mass (deep d t) ≤ profile d r * space I := by
  have u : t.only (· ∈ (univ : Finset I)) :=
    t.only_mono (uses_keys t) fun i _ => mem_univ i
  simpa only [Set.univ_inter,full_size] using depth_mass d t fr u top_flat rank

end Direct.Cut
