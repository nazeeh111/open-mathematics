import Std

/-! Integer valuations on finite multisets, represented by lists. -/
namespace Morgan
variable {α β : Type}

def bill (L : List α) (f : α → Int) : Int := (L.map f).sum

@[simp] theorem bill_nil (f : α → Int) : bill [] f = 0 := rfl
@[simp] theorem bill_cons (a : α) (L : List α) (f : α → Int) :
    bill (a::L) f = f a + bill L f := by simp [bill]

@[simp] theorem bill_append (L K : List α) (f : α → Int) :
    bill (L++K) f = bill L f + bill K f := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,Int.add_assoc]

theorem bill_congr {L : List α} {f g : α → Int} (h : ∀ a ∈ L, f a = g a) :
    bill L f = bill L g := by rw [bill,bill,List.map_congr_left h]

theorem bill_zero {L : List α} {f : α → Int} (h : ∀ a ∈ L, f a = 0) : bill L f = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [bill_cons,h _ List.mem_cons_self,Int.zero_add]
    exact ih (fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem bill_add (L : List α) (f g : α → Int) :
    bill L (fun a => f a + g a) = bill L f + bill L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [bill_cons,ih]
    omega

theorem bill_sub (L : List α) (f g : α → Int) :
    bill L (fun a => f a - g a) = bill L f - bill L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [bill_cons,ih]
    omega

theorem bill_neg (L : List α) (f : α → Int) :
    bill L (fun a => -f a) = - bill L f := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [bill_cons,ih]; omega

theorem bill_swap (L : List α) (K : List β) (f : α → β → Int) :
    bill L (fun a => bill K (f a)) = bill K (fun b => bill L (fun a => f a b)) := by
  induction L with
  | nil =>
    rw [bill_nil]
    exact (bill_zero (by simp)).symm
  | cons a L ih =>
    simp only [bill_cons,ih]
    exact (bill_add K (f a) (fun b => bill L (fun a => f a b))).symm

theorem bill_mono {L : List α} {f g : α → Int} (h : ∀ a ∈ L, f a ≤ g a) :
    bill L f ≤ bill L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a L ih =>
    rw [bill_cons,bill_cons]
    exact Int.add_le_add (h _ List.mem_cons_self) (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem bill_nonneg {L : List α} {f : α → Int} (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ bill L f := by
  have t := bill_mono (L := L) (f := fun _ => 0) (g := f) h
  rwa [bill_zero (f := fun _ => 0) (fun _ _ => rfl)] at t

theorem bill_positive {L : List α} {f : α → Int} {a : α} (mem : a ∈ L)
    (h : ∀ b ∈ L, 0 ≤ f b) (pos : 0 < f a) : 0 < bill L f := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons x L ih =>
    have t := h x List.mem_cons_self
    have n : ∀ y ∈ L, 0 ≤ f y := fun _ m => h _ (List.mem_cons_of_mem _ m)
    rw [bill_cons]
    rcases List.mem_cons.mp mem with rfl|hm
    · have := bill_nonneg n
      omega
    · have := ih hm n
      omega

theorem bill_map (L : List α) (g : α → β) (f : β → Int) :
    bill (L.map g) f = bill L (fun a => f (g a)) := by simp [bill,Function.comp_def]

end Morgan
