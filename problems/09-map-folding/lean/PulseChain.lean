import TileBalance

/-! Match tickets with the same column data and the same time.
Each chain starts at an unmatched lower marker, passes through
pairs, and terminates at the bottom exterior. -/
namespace Morgan.Sweep
variable {L K : List Record} {a b : Nat} {t d : Int} {r : Record}

structure Extract (r : Record) (L K : List Record) : Prop where
  sub : K ⊆ L
  lt : K.length < L.length
  sum : ∀ f : Record → Int, bill L f = f r + bill K f

theorem take_one (h : r ∈ L) : ∃ K, Extract r L K := by
  obtain ⟨X,Y,rfl⟩ := List.append_of_mem h
  refine ⟨X++Y,⟨?_,?_,?_⟩⟩
  · intro x hx
    simp only [List.mem_append,List.mem_cons] at *
    exact hx.imp_right Or.inr
  · simp
  intro f
  rw [bill_append,bill_cons,bill_append]
  omega

theorem negative {α : Type} {L : List α} {f : α → Int} (neg : bill L f < 0) :
    ∃ a ∈ L, f a < 0 := by
  apply Classical.byContradiction
  intro no
  have h : ∀ a ∈ L, 0 ≤ f a :=
    fun a m => Int.le_of_not_gt (fun t => no ⟨a,m,t⟩)
  have := bill_nonneg h
  omega

def owe (L : List Record) (x : Appointment) :=
  ∀ f : Appointment → Int, bill L (toll f) = -f x

theorem pays (h : owe L (t,.turn op a b)) : ∃ K, Extract (t,.cap op a b) L K := by
  let f (x : Appointment) : Int := if x = (t,.turn op a b) then 1 else 0
  have lt : bill L (toll f) < 0 := by rw [h f]; simp [f]
  obtain ⟨⟨u,m⟩,mem,mneg⟩ := negative lt
  cases m with
  | cap op' i j =>
    by_cases eq : (u,Event.turn op' i j) = (t,Event.turn op a b)
    · simp only [Prod.mk.injEq,Event.turn.injEq] at eq
      rcases eq with ⟨rfl,rfl,rfl,rfl⟩
      exact take_one mem
    · simp [toll,Tile.marks,dues,f,eq] at mneg
  | fork o i j =>
    by_cases e : i = j <;> simp [toll,Tile.marks,dues,f,e] at mneg
    split at mneg <;> omega
  | _ => simp [toll,Tile.marks,dues,f] at mneg

theorem accepts_pulse (h : owe L (t,.change d a b)) :
    (∃ K, Extract (t,.finish d a b) L K) ∨
      ∃ c e K, Extract (t,.through d a b c e) L K := by
  let f (x : Appointment) : Int := if x = (t,.change d a b) then 1 else 0
  have lt : bill L (toll f) < 0 := by rw [h f]; simp [f]
  obtain ⟨⟨u,m⟩,mem,mneg⟩ := negative lt
  have nonneg (x) : 0 ≤ f x := by unfold f; split <;> omega
  cases m with
  | through v i j c e =>
    by_cases eq : (u,Event.change v i j) = (t,Event.change d a b)
    · simp only [Prod.mk.injEq,Event.change.injEq] at eq
      rcases eq with ⟨rfl,rfl,rfl,rfl⟩
      exact .inr ⟨c,e,take_one mem⟩
    have z : f (u,.change v i j) = 0 := if_neg eq
    simp only [toll,Tile.marks,bill_cons,bill_nil,dues,z] at mneg
    have := nonneg (u,.change v c e)
    omega
  | finish v i j =>
    by_cases eq : (u,Event.change v i j) = (t,Event.change d a b)
    · simp only [Prod.mk.injEq,Event.change.injEq] at eq
      rcases eq with ⟨rfl,rfl,rfl,rfl⟩
      exact .inl (take_one mem)
    have z : f (u,.change v i j) = 0 := if_neg eq
    simp [toll,Tile.marks,dues,z] at mneg
  | skip v i j k =>
    have := nonneg (u,.change v j k)
    simp only [toll,Tile.marks,dues,bill_cons,bill_nil] at mneg
    omega
  | _ => simp [toll,Tile.marks,dues,f] at mneg

def rayPorts (a : Nat) (s : Int) : List Nat → List Gap
  | [] => [gap a 0 0]
  | b::l => gap a b s :: rayPorts b 0 l

abbrev Pairing := List (Nat × Nat)

def pulses (d : Int) (F : Event → Int) (l : Pairing) :=
  bill l (fun x => F (.change d x.1 x.2))

def value (p : Meter) (f : Event → Int) := price p (payEvent f)

def wave (a b : Nat) (d : Int) (l : Pairing) (p : Rate) (f : Event → Int) :=
  bill (rayPorts a 0 (l.map Prod.fst)) (p true) +
  bill (rayPorts b 0 (l.map Prod.snd)) (p false) + pulses d f l

theorem chain {L : List Record} {a b : Nat} (h : owe L (t,.change d a b)) :
    ∃ (l : Pairing) (K : List Record), K ⊆ L ∧ K.length < L.length ∧ Paired K ∧
      ∀ p f, bill L (value p f) = wave a b d l (p t) f + bill K (value p f) := by
  rcases accepts_pulse h with ⟨K,x⟩ | ⟨c,e,T,x⟩
  · refine ⟨[],K,x.sub,x.lt,?_,?_⟩
    · intro f
      have eq := h f
      rw [x.sum] at eq
      simp only [toll,Tile.marks,bill_nil,bill_cons,dues] at eq
      omega
    intro p f
    rw [x.sum]
    simp [wave,pulses,rayPorts,value,price,cost,Tile.marks,Tile.ports,payEvent]
  · have next : owe T (t,.change d c e) := by
      intro f
      have eq := h f
      rw [x.sum] at eq
      simp only [toll,Tile.marks,bill_nil,bill_cons,dues] at eq
      omega
    obtain ⟨l,K,sub,lt,good,eq⟩ := chain next
    refine ⟨(c,e)::l,K,fun _ m => x.sub (sub m),Nat.lt_trans lt x.lt,good,?_⟩
    intro p f
    rw [x.sum,eq]
    simp [wave,pulses,rayPorts,value,price,cost,Tile.marks,Tile.ports,payEvent]
    omega
termination_by L.length
decreasing_by exact x.lt

end Morgan.Sweep
