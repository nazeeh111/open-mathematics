import Charges
import DiskCuts

/-! Assign integral abscissae to parse events. A vertical cut gives one
unit of displacement to each of its two sides in opposite directions.
The circulation equations force the two visits of a vertex to agree. -/
namespace Morgan.Disk

variable {o : Outline} {E W : List Cut} {y : Nat → Nat}

def crossed (x z k : Nat) : Int := if x ≤ k ∧ k < z then 1 else 0

def slope (o : Outline) (c : Cut) : Int := if o.pos c.a then 1 else -1

def displacement (o : Outline) (x : Nat) (c : Cut) : Int :=
  if c.a < x ∧ x ≤ c.b then slope o c else 0

def clock (o : Outline) (W : List Cut) (x : Nat) := bill W (displacement o x)

theorem start (o : Outline) (W : List Cut) : clock o W 0 = 0 := by
  apply bill_zero
  simp [displacement]

private theorem diff (o : Outline) {x z : Nat} (le : x ≤ z) (c : Cut) (lt : c.a < c.b) :
    displacement o z c - displacement o x c =
      crossed x z (c.top o) - crossed x z (c.bot o) := by
  unfold displacement slope crossed Cut.top Cut.bot
  cases e : o.pos c.a <;> simp only [if_true,Bool.false_eq_true,if_false] <;>
    split <;> split <;> split <;> split <;> omega

private theorem conserved (w : Measured o E W y) (f : Nat → Int) (l : List Nat)
    (cv : ∀ c ∈ W, (source o c ∈ l ∨ f (source o c) = 0) ∧
      (target o c ∈ l ∨ f (target o c) = 0)) (bits : ∀ i, f i = 0 ∨ f i = 1) :
    bill W (fun c => f (source o c) - f (target o c)) = 0 := by
  induction l generalizing f with
  | nil =>
    apply bill_zero
    intro c hc
    have := cv c hc
    simp only [List.not_mem_nil,false_or] at this
    rw [this.1,this.2,Int.sub_self]
  | cons i l ih =>
    have p (g : Nat → Int) (u : Nat) (t : u ∈ i::l ∨ f u = 0) (z : g i = 0)
        (e : ∀ a, a ≠ i → g a = f a) : u ∈ l ∨ g u = 0 := by
      by_cases eq : u = i
      · exact .inr (eq ▸ z)
      rw [e u eq]
      simp only [List.mem_cons,eq,false_or] at t
      exact t
    rcases bits i with h|h
    · exact ih f (fun c hc => ⟨p f _ (cv c hc).1 h (by simp),p f _ (cv c hc).2 h (by simp)⟩) bits
    let g a := if a = i then 0 else f a
    have z : g i = 0 := if_pos rfl
    have e (a) (ne : a ≠ i) : g a = f a := if_neg ne
    have b (a) : g a = 0 ∨ g a = 1 := by
      by_cases ai : a = i
      · exact .inl (ai ▸ z)
      rw [e _ ai]
      exact bits a
    have hg := ih g (fun c hc => ⟨p g _ (cv c hc).1 z e,p g _ (cv c hc).2 z e⟩) b
    have eq (a) : f a = g a + Flow.point a i := by
      unfold g Flow.point
      split
      · subst a; omega
      · omega
    have eqn : bill W (fun c => f (source o c) - f (target o c)) =
        bill W (fun c => g (source o c) - g (target o c)) +
        bill W (fun c => Flow.point (source o c) i - Flow.point (target o c) i) := by
      rw [← bill_add]
      apply bill_congr
      intro c _
      rw [eq (source o c),eq (target o c)]
      omega
    rw [eqn,hg,Int.zero_add]
    exact w.conservation i

def Paired (o : Outline) (x z : Nat) :=
  ∀ i, i ≤ o.n → (x ≤ o.u i ∧ o.u i < z ↔ x ≤ o.v i ∧ o.v i < z)

theorem same_time (s : Slots o) (m : Mesh o E) (w : Measured o E W y)
    {x z : Nat} (le : x ≤ z) (p : Paired o x z) : clock o W z = clock o W x := by
  let f i := crossed x z (o.u i)
  have bounds (c) (hc : c ∈ W) : source o c ≤ o.n ∧ target o c ≤ o.n :=
    ⟨s.colMax (m.good _ (w.sub hc)).max.1,s.colMax (m.good _ (w.sub hc)).max.2⟩
  have eq : clock o W z - clock o W x =
      bill W (fun c => f (source o c) - f (target o c)) := by
    unfold clock
    rw [← bill_sub]
    apply bill_congr
    intro c hc
    have g := m.good _ (w.sub hc)
    have q := p _ (bounds c hc).2
    unfold f
    rw [diff o le _ g.lt,(g.proj s).1]
    unfold crossed
    rw [(g.proj s).2] at q
    simp only [q]
  have ok := conserved w f (List.range (o.n+1)) (fun c hc =>
    ⟨.inl (List.mem_range.mpr (Nat.lt_succ_of_le (bounds c hc).1)),
     .inl (List.mem_range.mpr (Nat.lt_succ_of_le (bounds c hc).2))⟩)
    (by intro a; unfold f crossed; split <;> simp)
  omega

theorem anchor (s : Slots o) (m : Mesh o E) (w : Measured o E W y) :
    clock o W 2 = 0 := by
  rw [← start o W]
  apply same_time s m w (by omega)
  intro i hi
  by_cases e : i = 0
  · simp [e,s.zero]
  have aux (a) (h : o.col a = i) : 2 ≤ a := by
    have hl := (s.upper (Nat.zero_le o.n)).2.1
    have hr := (s.lower (Nat.zero_le o.n)).2.1
    rw [s.zero.1] at hl
    rw [s.zero.2] at hr
    by_cases x : a = 0
    · rw [x,hl] at h; omega
    by_cases q : a = 1
    · rw [q,hr] at h; omega
    omega
  have := aux _ (s.upper hi).2.1
  have := aux _ (s.lower hi).2.1
  omega

def tick (o : Outline) (W : List Cut) (c : Cut) : Int :=
  bill W (fun d => if d = c then slope o d else 0)

theorem advance (o : Outline) {c : Cut} (h : c ∈ W) :
    if o.pos c.a then 0 < tick o W c else tick o W c < 0 := by
  unfold tick
  split
  next e =>
    apply bill_positive h
    · intro b _
      by_cases bc : b = c <;> simp [bc,slope,e]
    simp [slope,e]
  next e =>
    have r : 0 < bill W (fun d => -(if d = c then slope o d else 0)) := by
      apply bill_positive h
      · intro b _
        by_cases bc : b = c <;> simp [bc,slope,e]
      simp [slope,e]
    rw [bill_neg] at r
    omega

#print axioms same_time
end Morgan.Disk
