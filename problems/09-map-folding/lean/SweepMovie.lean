import SweepPath

namespace Morgan.Sweep

def Move.a : Move → Nat
  | .nest _ _ _ a _ _ | .bend _ a _ _ _ _ => a

def Move.b : Move → Nat
  | .nest _ _ _ _ b _ => b
  | .bend .. => 0

def Move.sound (m : Move) := ∀ e ∈ m.events, e.positive

theorem ray_path (a : Nat) (s : Int) {l : List Nat} (p : ∀ i ∈ l, i ≠ 0) :
    Path a (rayPorts a s l) 0 := by
  induction l generalizing a s with
  | nil => exact Path.single (gap a 0 0)
  | cons b l ih =>
    exact Path.cons (g := gap a b s) (ih b 0 fun i h => p i (List.mem_cons_of_mem _ h))
      (fun e => False.elim (p b List.mem_cons_self e))

theorem exp_path {a b i j : Nat} {s : Int} (hi : i ≠ 0) (hj : j ≠ 0) :
    Path a (expanded a i j b s) b := by
  unfold expanded
  split
  · exact Path.cons (g := gap a i s) (Path.single (gap i b 0)) (fun e => False.elim (hi e))
  · exact Path.cons (g := gap a i s) (Path.cons (g := gap i j 0) (Path.single (gap j b 0))
      (fun e => False.elim (hj e))) (fun e => False.elim (hi e))

theorem Move.path {m : Move} (g : m.sound) (op : Bool) : Path m.a (m.ports op) m.b := by
  cases m with
  | nest dir i j a b s =>
    have ok : i ≠ 0 ∧ j ≠ 0 := g (.turn dir i j) List.mem_cons_self
    simp only [Move.ports,Move.a,Move.b]
    split
    · exact Path.single (gap a b s)
    · exact exp_path ok.1 ok.2
  | bend d a s i j l =>
    have ok : i ≠ 0 ∧ j ≠ 0 := g (.change d i j) List.mem_cons_self
    have ps (x) (h : x ∈ l) : x.1 ≠ 0 ∧ x.2 ≠ 0 :=
      g (.change d x.1 x.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,h,rfl⟩))
    simp only [Move.ports,Move.a,Move.b]
    split
    · apply Path.cons (g := gap a i s) _ (fun e => False.elim (ok.1 e))
      apply ray_path
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact (ps x hx).1
    · apply Path.cons (g := gap a j (s+d)) _ (fun e => False.elim (ok.2 e))
      apply ray_path
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact (ps x hx).2

theorem Move.nonempty (m : Move) (op : Bool) : m.ports op ≠ [] := by
  cases m <;> simp only [Move.ports,Move.a,Move.b] <;> split <;> simp [expanded] <;> split <;> simp

def supply (C : List Gap) : Stock := fun g => bill C (unit g)

theorem refresh (L R : List Gap) (m : Move) :
    replenish (supply (L++(m.ports true++R))) m = supply (L++(m.ports false++R)) := by
  funext g
  simp [replenish,supply]
  omega

def playable (m : Move) (L R : List Gap) (y : Nat → Nat) :=
  m.sound ∧ Part m.a m.b L R ∧ Rising y (L++(m.ports true++R)) ∧ Down y m

inductive Movie (y : Nat → Nat) : List Gap → List Move → Prop where
  | last C : Movie y C []
  | step {L R : List Gap} {m : Move} {M} (a : playable m L R y)
      (next : Movie y (L++(m.ports false++R)) M) :
      Movie y (L++(m.ports true++R)) (m::M)

theorem play {M C y} (u : Path 0 C 0) (r : Rising y C)
    (v : ∀ m ∈ M, Move.sound m) (act : Run y (supply C) M) : Movie y C M := by
  induction M generalizing C with
  | nil => exact .last C
  | cons m M ih =>
    cases act with
    | take stock down next =>
      have q := v m List.mem_cons_self
      have sub : m.ports true ⊆ C := fun g mem => counted (stock g mem)
      obtain ⟨L,R,pc,rfl⟩ := window u r (m.path q true) (m.nonempty true) sub
      refine .step ⟨q,pc,r,down⟩ (ih (pc.path (m.path q false)) ?_
        (fun a h => v a (List.mem_cons_of_mem _ h)) ?_)
      · intro g h
        simp only [List.mem_append] at h
        rcases h with a|a|a
        · exact r _ (List.mem_append.mpr (.inl a))
        · exact down _ a
        · exact r _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr a))))
      · rwa [refresh] at next

def events (M : List Move) := M.flatMap Move.events

theorem column_bill (M : List Move) (f : Event → Int) :
    ColumnPrices M f = bill (events M) f := by
  unfold ColumnPrices events
  induction M with
  | nil => rfl
  | cons m M ih => rw [List.flatMap_cons,bill_append,bill_cons,ih]

theorem same_support {α : Type} [DecidableEq α] {I J : List α}
    (eq : ∀ f : α → Int, bill I f = bill J f) (a : α) : a ∈ I ↔ a ∈ J := by
  constructor
  · intro h
    apply counted
    rw [← eq]
    exact countP h
  · intro h
    apply counted
    rw [eq]
    exact countP h

theorem movie {o : Disk.Outline} {I} (cv : Cover o I) (h : Accept o 0 o.size 0) :
    ∃ y M, Movie y [blank] M ∧ ∀ f : Event → Int, bill (events M) f = bill I f := by
  obtain ⟨y,M,v,w⟩ := run_exists cv h
  have eq := fun f => (column_bill M f).symm.trans (w f)
  have fst : first = supply [blank] := by funext g; simp [first,supply]
  rw [fst] at v
  refine ⟨y,M,play (Path.single blank) ?_ ?_ v,eq⟩
  · intro g t
    have := List.mem_singleton.mp t
    subst g
    simp [Ordered,blank,gap]
  intro m hm e he
  exact cv.positive e ((same_support eq e).mp (List.mem_flatMap.mpr ⟨m,hm,he⟩))

#print axioms movie
end Morgan.Sweep
