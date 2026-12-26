import PulseChain

namespace Morgan.Sweep

inductive Move where
  | nest (openLeft : Bool) (i j a b : Nat) (s : Int)
  | bend (d : Int) (a : Nat) (s : Int) (i j : Nat) (l : Pairing)
deriving Repr, DecidableEq

def Move.events : Move → List Event
  | .nest op i j .. => [.turn op i j]
  | .bend d _ _ i j l => (.change d i j)::l.map (fun p => .change d p.1 p.2)

def expanded (a i j b : Nat) (s : Int) :=
  if i = j then [gap a i s,gap i b 0] else [gap a i s,gap i j 0,gap j b 0]

def Move.ports (use : Bool) : Move → List Gap
  | .nest op i j a b s => if use = op then [gap a b s] else expanded a i j b s
  | .bend d a s i j l =>
    if use then gap a i s :: rayPorts i 0 (l.map Prod.fst)
    else gap a j (s+d) :: rayPorts j 0 (l.map Prod.snd)

abbrev Step := Int × Move

def work (p : Meter) (f : Event → Int) (s : Step) : Int :=
  bill (s.2.ports true) (p s.1 true) + bill (s.2.ports false) (p s.1 false) +
    bill s.2.events f

def startTile : Tile → Prop
  | .fork .. | .skip .. => True
  | _ => False

def capHeight (y : Nat → Nat) (r : Record) :=
  match r.2 with
  | .finish _ a _ => y a
  | _ => 0

def visitor (y : Nat → Nat) (k : Nat) (z : Appointment) : Int :=
  match z.2 with
  | .turn .. => -1
  | .change _ a _ => (y a : Int) - k

theorem starts {L : List Record} {y : Nat → Nat} (h : Paired L)
    (cl : ∀ a ∈ L, Proper y a) (live : L ≠ []) : ∃ x ∈ L, startTile x.2 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨k,hk⟩ := Flow.bound L (capHeight y)
  have pos (a) (ha : a ∈ L) : 0 < toll (visitor y k) a := by
    have neg : ¬startTile a.2 := fun m => no ⟨a,ha,m⟩
    have b := hk a ha
    have pr := cl _ ha
    rcases a with ⟨t,r⟩
    cases r <;>
      simp [Proper,startTile,capHeight,toll,Tile.marks,dues,visitor] at neg b pr ⊢ <;> omega
  obtain ⟨x,m⟩ : ∃ x, x ∈ L := by
    cases L with
    | nil => contradiction
    | cons a l => exact ⟨a,List.mem_cons_self⟩
  have hi := bill_positive m (fun a ha => Int.le_of_lt (pos _ ha)) (pos _ m)
  rw [h] at hi
  omega

variable {L K : List Record} {t d s : Int} {op : Bool} {i j a b : Nat}

def Bundle (L : List Record) (u : Step) (K : List Record) :=
  K ⊆ L ∧ K.length < L.length ∧ Paired K ∧
    ∀ p f, bill L (value p f) = work p f u + bill K (value p f)

theorem opening (h : Paired L) (x : Extract (t,.fork op i j a b s) L K) :
    ∃ T, Bundle L (t,.nest op i j a b s) T := by
  by_cases e : i = j
  · subst j
    refine ⟨K,x.sub,x.lt,?_,?_⟩
    · intro f
      have eq := h f
      rw [x.sum] at eq
      simpa [toll,Tile.marks,dues] using eq
    intro p f
    rw [x.sum]
    cases op <;> simp [work,Move.events,Move.ports,expanded,value,price,cost,Tile.ports,
      Tile.marks,payEvent]
  have k : owe K (t,.turn op i j) := by
    intro f
    have eq := h f
    rw [x.sum] at eq
    simp [toll,Tile.marks,dues,e] at eq
    omega
  obtain ⟨T,y⟩ := pays k
  refine ⟨T,fun _ m => x.sub (y.sub m),Nat.lt_trans y.lt x.lt,?_,?_⟩
  · intro f
    have eq := k f
    rw [y.sum] at eq
    simp [toll,Tile.marks,dues] at eq
    omega
  intro p f
  rw [x.sum,y.sum]
  cases op <;> simp [work,Move.events,Move.ports,expanded,value,price,cost,Tile.ports,
    Tile.marks,payEvent,e] <;> omega

theorem bending (h : Paired L) (x : Extract (t,.skip d a i j s) L K) :
    ∃ l T, Bundle L (t,.bend d a s i j l) T := by
  have k : owe K (t,.change d i j) := by
    intro f
    have eq := h f
    rw [x.sum] at eq
    simp [toll,Tile.marks,dues] at eq
    omega
  obtain ⟨l,T,sub,lt,bal,eq⟩ := chain k
  refine ⟨l,T,fun _ m => x.sub (sub m),Nat.lt_trans lt x.lt,bal,?_⟩
  intro p f
  rw [x.sum,eq]
  simp [work,Move.events,Move.ports,value,price,cost,Tile.ports,Tile.marks,payEvent,
    wave,pulses,bill_map]
  omega

theorem first_bundle {y : Nat → Nat} (h : Paired L)
    (cl : ∀ a ∈ L, Proper y a) (live : L ≠ []) : ∃ u K, Bundle L u K := by
  obtain ⟨⟨t,r⟩,m,hr⟩ := starts h cl live
  obtain ⟨K,x⟩ := take_one m
  cases r with
  | fork op i j a b s => exact ⟨_,opening h x⟩
  | skip d a i j s =>
    obtain ⟨l,T,b⟩ := bending h x
    exact ⟨_,T,b⟩
  | _ => exact False.elim hr

theorem pack {L : List Record} {y : Nat → Nat} (h : Paired L)
    (cl : ∀ a ∈ L, Proper y a) : ∃ S : List Step,
    ∀ p f, bill L (value p f) = bill S (work p f) := by
  by_cases live : L = []
  · exact ⟨[],by simp [live]⟩
  obtain ⟨u,K,sub,lt,hk,eq⟩ := first_bundle h cl live
  obtain ⟨S,hS⟩ := pack hk (y := y) (fun a m => cl _ (sub m))
  exact ⟨u::S,by intro p f; rw [bill_cons,eq,hS]⟩
termination_by L.length
decreasing_by exact lt

structure Agenda (I : List Event) (S : List Step) (y : Nat → Nat) : Prop where
  accounts : ∀ (p : Meter) (f : Event → Int), Law y p → (∀ t g, 0 ≤ p t true g) →
    bill S (work p f) ≤ bill I f + p 0 true blank

theorem extract {o : Disk.Outline} {I : List Event} (cv : Cover o I)
    (a : Accept o 0 o.size 0) : ∃ S y, Agenda I S y := by
  obtain ⟨y,J,L,leg,eq⟩ := ledger cv a
  obtain ⟨S,hS⟩ := pack leg.paired leg.proper
  refine ⟨S,y,⟨?_⟩⟩
  intro p f law pos
  have r := leg.inequality p (payEvent f) law pos
  have e : bill J (amount (payEvent f)) = bill I f :=
    (bill_congr (fun a _ => ticket f a)).trans (eq f)
  rw [← hS,e.symm]
  exact r

#print axioms extract
end Morgan.Sweep
