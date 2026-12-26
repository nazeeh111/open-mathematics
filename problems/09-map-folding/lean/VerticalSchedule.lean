import GroupMoves

namespace Morgan.Sweep

def unit {α : Type} [DecidableEq α] (u v : α) : Int := if u = v then 1 else 0

theorem countNN {α : Type} [DecidableEq α] (L : List α) (x : α) : 0 ≤ bill L (unit x) := by
  apply bill_nonneg
  intro a _
  unfold unit
  split <;> omega

theorem countP {α : Type} [DecidableEq α] {L : List α} {x : α} (m : x ∈ L) :
    0 < bill L (unit x) := by
  apply bill_positive m
  · intro a _; unfold unit; split <;> omega
  simp [unit]

theorem counted {α : Type} [DecidableEq α] {L : List α} {x : α} (m : 0 < bill L (unit x)) :
    x ∈ L := by
  apply Classical.byContradiction
  intro no
  have z : bill L (unit x) = 0 := by
    apply bill_zero
    intro a h; unfold unit; exact if_neg (fun (e : x = a) => no (e.symm ▸ h))
  omega

def need (x : Gap) (t : Int) (m : Step) : Int :=
  (if m.1 ≤ t then bill (m.2.ports true) (unit x) else 0) -
  (if m.1 < t then bill (m.2.ports false) (unit x) else 0)

def checkAt (x : Gap) (t : Int) : Meter :=
  fun k flag g => if flag then (if k ≤ t then unit x g else 0)
    else if k < t then -unit x g else 0

theorem lawAt (y : Nat → Nat) (x : Gap) (t : Int) : Law y (checkAt x t) := by
  intro g _ i j h
  simp only [checkAt,unit,Bool.false_eq_true,if_false,if_true]
  (repeat' split) <;> omega

def nilEvent : Event → Int := fun _ => 0

theorem need_check (x : Gap) (t : Int) (m : Step) :
    need x t m = work (checkAt x t) nilEvent m := by
  have u : bill m.2.events nilEvent = 0 := bill_zero (fun _ _ => rfl)
  have a : bill (m.2.ports true) ((checkAt x t) m.1 true) =
      if m.1 ≤ t then bill (m.2.ports true) (unit x) else 0 := by
    split
    next e => apply bill_congr; intro h _; simp [checkAt,e]
    next e => exact bill_zero (fun _ _ => by simp [checkAt,e])
  have b : bill (m.2.ports false) ((checkAt x t) m.1 false) =
      if m.1 < t then -bill (m.2.ports false) (unit x) else 0 := by
    split
    next e =>
      rw [← bill_neg]
      apply bill_congr
      intro h _
      simp [checkAt,e]
    next e => exact bill_zero (fun _ _ => by simp [checkAt,e])
  rw [work,u,a,b,need]
  split <;> split <;> omega

abbrev Stock := Gap → Int
def first : Stock := fun g => unit g blank

def replenish (h : Stock) (m : Move) : Stock := fun g =>
  h g - bill (m.ports true) (unit g) + bill (m.ports false) (unit g)

def Budget (h : Stock) (S : List Step) :=
  ∀ k ∈ S, ∀ g, bill S (need g k.1) ≤ h g

def Down (y : Nat → Nat) (m : Move) :=
  ∀ g ∈ m.ports false, Ordered y g

def ColumnPrices (M : List Move) (f : Event → Int) := bill M (fun m => bill m.events f)

variable {y : Nat → Nat} {I : List Event} {S : List Step}

theorem Agenda.budget (a : Agenda I S y) : Budget first S := by
  intro k _ g
  have r := a.accounts (checkAt g k.1) nilEvent (lawAt _ _ _) (by
    intro t h; simp only [checkAt,unit,if_true]; (repeat' split) <;> omega)
  rw [bill_zero (f := nilEvent) (fun _ _ => rfl),Int.zero_add] at r
  rw [bill_congr (fun m _ => need_check g k.1 m)]
  apply Int.le_trans r
  simp only [first,checkAt,unit,if_true]
  (repeat' split) <;> omega

theorem Agenda.names (a : Agenda I S y) (f : Event → Int) :
    bill S (fun m => bill m.2.events f) = bill I f := by
  have le (g : Event → Int) : bill S (fun m => bill m.2.events g) ≤ bill I g := by
    have t := a.accounts priceZero g (by intro g _ a b _; exact Int.le_refl _) (fun _ _ => Int.le_refl _)
    have e : bill S (work priceZero g) = bill S (fun m => bill m.2.events g) := by
      apply bill_congr
      intro m _
      unfold work
      rw [bill_zero (f := priceZero _ true) (fun _ _ => rfl),
          bill_zero (f := priceZero _ false) (fun _ _ => rfl),Int.zero_add,Int.zero_add]
    rw [e] at t
    exact Int.le_trans t (by simp [priceZero])
  have u := le f
  have v := le (fun i => - f i)
  simp only [bill_neg] at v
  omega

open Classical in
theorem Agenda.down (a : Agenda I S y) : ∀ m ∈ S, Down y m.2 := by
  let p : Meter := fun _ use g => if use = false ∧ ¬ Ordered y g then 1 else 0
  have law : Law y p := by intro g h _ _ _; simp [p,h]
  have all := a.accounts p nilEvent law (by intro t h; simp [p])
  rw [bill_zero (f := nilEvent) (fun _ _ => rfl)] at all
  have zero (m : Step) : work p nilEvent m = bill (m.2.ports false) (p m.1 false) := by
    unfold work
    rw [bill_zero (f := nilEvent) (fun _ _ => rfl),
        bill_zero (f := p m.1 true) (by intro x _; simp [p]),Int.zero_add,Int.add_zero]
  have nn (t g) : 0 ≤ p t false g := by unfold p; split <;> omega
  intro m h g hg
  apply Classical.byContradiction
  intro bad
  have pos : 0 < bill S (work p nilEvent) := by
    apply bill_positive h
    · intro k _; rw [zero]; exact bill_nonneg (fun x _ => nn k.1 x)
    rw [zero]
    exact bill_positive hg (fun x _ => nn m.1 x) (by simp [p,bad])
  have z : p 0 true blank = 0 := by simp [p]
  omega

theorem least (s : S ≠ []) : ∃ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 := by
  induction S with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l; exact ⟨a,by simp⟩
    obtain ⟨b,m,k⟩ := ih h
    by_cases e : a.1 ≤ b.1
    · refine ⟨a, List.mem_cons_self,?_⟩
      intro c mc
      rcases List.mem_cons.mp mc with rfl | x
      · omega
      exact Int.le_trans e (k c x)
    refine ⟨b,List.mem_cons_of_mem _ m,?_⟩
    intro c mc
    rcases List.mem_cons.mp mc with rfl | x
    · omega
    exact k c x

inductive Run (y : Nat → Nat) : Stock → List Move → Prop where
  | stop (h) : Run y h []
  | take {h : Stock} {m : Move} {M : List Move} (inStock : ∀ g ∈ m.ports true, 0 < h g) (down : Down y m)
      (next : Run y (replenish h m) M) : Run y h (m::M)

theorem schedule {S : List Step} {h : Stock} (b : Budget h S)
    (ord : ∀ m ∈ S, Down y m.2) :
    ∃ M, Run y h M ∧ ∀ f, ColumnPrices M f = bill S (fun m => bill m.2.events f) := by
  by_cases empty : S = []
  · subst S; exact ⟨[],.stop _,fun _ => rfl⟩
  obtain ⟨m,hm,low⟩ := least empty
  obtain ⟨X,Z,e⟩ := List.append_of_mem hm
  let K := X++Z
  have sub : K ⊆ S := by
    rw [e]
    intro i hi
    simp only [K,List.mem_append,List.mem_cons] at *
    exact hi.imp_right Or.inr
  have eq (f : Step → Int) : bill S f = f m + bill K f := by
    rw [e,bill_append,bill_cons]
    unfold K
    rw [bill_append]
    omega
  have act (g) (mem : g ∈ m.2.ports true) : 0 < h g := by
    have lim := b _ hm g
    have aux (k) (mk : k ∈ S) : need g m.1 k = if k.1 ≤ m.1 then
        bill (k.2.ports true) (unit g) else 0 := by
      rw [need,if_neg (Int.not_lt.mpr (low k mk)),Int.sub_zero]
    have pos : 0 < bill S (need g m.1) := by
      apply bill_positive hm
      · intro k mk
        rw [aux k mk]
        split
        · exact countNN _ _
        · omega
      rw [aux m hm,if_pos (Int.le_refl _)]
      exact countP mem
    omega
  have bd : Budget (replenish h m.2) K := by
    intro k hk g
    have q := low k (sub hk)
    have lim := b k (sub hk) g
    rw [eq,need,if_pos q] at lim
    have := countNN (m.2.ports false) g
    unfold replenish
    split at lim <;> omega
  obtain ⟨M,u,v⟩ := schedule bd (fun _ p => ord _ (sub p))
  refine ⟨m.2::M,.take act (ord _ hm) u,?_⟩
  intro f
  rw [eq,← v,ColumnPrices,bill_cons]
  rfl
termination_by S.length
decreasing_by rw [e]; simp <;> omega

theorem run_exists {o : Disk.Outline} (cv : Cover o I) (h : Accept o 0 o.size 0) :
    ∃ y M, Run y first M ∧ ∀ f, ColumnPrices M f = bill I f := by
  obtain ⟨S,y,ag⟩ := extract cv h
  obtain ⟨M,a,b⟩ := schedule ag.budget ag.down
  exact ⟨y,M,a,fun f => (b f).trans (ag.names f)⟩

#print axioms run_exists
end Morgan.Sweep
