import Std

/-! A finite family of directed cuts. Node zero represents the two
outer slots together. Interior edges strictly increase in height.
Replace each cut by one or more copies so that inflow equals
outflow at every vertex. The multiplicities will be lengths. -/
namespace Morgan.Flow

variable {α : Type} {E : List α} {u v : α → Nat} {y : Nat → Nat}

def point (i j : Nat) : Int := if i = j then 1 else 0

def net (u v : α → Nat) (w : List α) (j : Nat) : Int :=
  (w.map fun a => point (u a) j - point (v a) j).sum

@[simp] theorem nil_net (j : Nat) : net u v [] j = 0 := rfl

theorem cons_net (a : α) (w : List α) (j : Nat) :
    net u v (a::w) j = point (u a) j - point (v a) j + net u v w j := by
  simp [net]

theorem append_net (w z : List α) (j : Nat) :
    net u v (w++z) j = net u v w j + net u v z j := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.cons_append,cons_net,cons_net,ih,Int.add_assoc]

theorem opposite (w : List α) (j : Nat) : net u v w j = - net v u w j := by
  induction w with
  | nil => simp
  | cons a w ih => rw [cons_net,cons_net,ih]; omega

def Extend (E : List α) (u v : α → Nat) :=
  ∀ a ∈ E, v a ≠ 0 → ∃ b ∈ E, u b = v a

def Drops (E : List α) (u v : α → Nat) (y : Nat → Nat) :=
  ∀ a ∈ E, u a ≠ 0 → v a ≠ 0 → y (v a) < y (u a)

theorem escape (ext : Extend E u v) (drop : Drops E u v y) (a : α) (ha : a ∈ E) :
    ∃ w : List α, w ⊆ E ∧ ∀ j, net u v w j = point (v a) j - point 0 j := by
  by_cases za : v a = 0
  · exact ⟨[],by simp,by simp [za]⟩
  obtain ⟨b,hb,e⟩ := ext a ha za
  by_cases zb : v b = 0
  · refine ⟨[b],by simp [hb],fun j => ?_⟩
    rw [cons_net,e,zb,nil_net,Int.add_zero]
  have zb' : u b ≠ 0 := e ▸ za
  have lt := drop b hb zb' zb
  obtain ⟨w,sub,netw⟩ := escape ext drop b hb
  refine ⟨b::w,?_,fun j => ?_⟩
  · intro c h
    rcases List.mem_cons.mp h with rfl|hw
    · exact hb
    · exact sub hw
  rw [cons_net,netw,e]
  omega
termination_by y (v a)
decreasing_by rw [← e]; exact lt

theorem bound (l : List α) (f : α → Nat) : ∃ k, ∀ i ∈ l, f i < k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+f x+1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · omega
    · have := hk i mem
      omega

theorem positive (up : Extend E v u) (down : Extend E u v) (drop : Drops E v u y) :
    ∃ w : List α, w ⊆ E ∧ E ⊆ w ∧ ∀ j, net u v w j = 0 := by
  obtain ⟨k,hk⟩ := bound E (fun a => y (v a))
  have neg : Drops E u v (fun i => k - y i) := by
    intro a ha hu hv
    have t := drop a ha hv hu
    have b := hk a ha
    dsimp
    omega
  suffices ∀ l : List α, l ⊆ E →
      ∃ w : List α, w ⊆ E ∧ l ⊆ w ∧ ∀ j, net u v w j = 0 from this E (fun _ h => h)
  intro l
  induction l with
  | nil => exact fun _ => ⟨[],by simp,by simp,by simp⟩
  | cons a l ih =>
    intro sub
    have ha : a ∈ E := sub (by simp)
    obtain ⟨w,we,lw,bw⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨p,pe,bp⟩ := escape up drop a ha
    obtain ⟨q,qe,bq⟩ := escape down neg a ha
    refine ⟨a::(p++q++w),?_,?_,fun j => ?_⟩
    · intro b h
      simp only [List.mem_cons,List.mem_append] at h
      rcases h with rfl|((x|x)|x)
      · exact ha
      · exact pe x
      · exact qe x
      · exact we x
    · intro b h
      rcases List.mem_cons.mp h with rfl|m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (lw m)))
    · rw [cons_net,append_net,append_net,bw,bq,opposite p,bp]
      omega

#print axioms positive
end Morgan.Flow
