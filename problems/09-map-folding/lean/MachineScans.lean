import MachineBlocks

/-! Travel and rewriting on one track. A scan over an interval of
length d performs d tests, d moves and one exit test. The word of
choices may be arbitrary, including during a scan that writes it. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine.Block
variable {A : Type} {b : Nat → Bool} {t d : Nat} {x : Head A}

def one (g : A → Bool → A) (way : Direction) : Block A where
  Q := Unit
  finite := .one
  start := ()
  step _ a bit := ⟨none,g a bit,way⟩

theorem executes_one (g : A → Bool → A) (way : Direction) :
    Executes (one g way) b t x 1 (x.change (g x.see (b t)) way) :=
  Path.go (p := one g way) (b := b) (t := t) (x := x) (s := ()) rfl .stop

def walk (way : Direction) : Block A := one (fun a _ => a) way

theorem executes_walk (way : Direction) :
    Executes (walk way) b t x 1 ⟨move way x.pos,x.cells⟩ := by
  simpa only [Head.same] using (executes_one (x := x) (b := b) (t := t) (fun a _ => a) way)

def back (origin : A → Bool) := loop (fun a => !(origin a)) (walk .left)

theorem back_home {origin : A → Bool} {f : Nat → A}
    (h : ∀ i, origin (f i) = decide (i = 0)) :
    Executes (back origin) b t ⟨d,f⟩ (2*d+1) ⟨0,f⟩ := by
  induction d generalizing t with
  | zero =>
    apply loop_done
    simp [Head.see,h]
  | succ d ih =>
    rw [show 2*(d+1)+1 = 1+1+(2*d+1) by omega]
    apply loop_more _ (executes_walk .left)
    · exact ih
    · simp [Head.see,h]

def scan (test : A → Bool) (g : A → Bool → A) := loop test (one g .right)

/-- Cells below i already have their final values. -/
def splice (f h : Nat → A) (i j : Nat) := if j < i then h j else f j

theorem scan_right {test : A → Bool} {g : A → Bool → A} {f h : Nat → A}
    (inside : ∀ i, i < d → test (f i) = true)
    (stop : test (f d) = false)
    (write : ∀ i, i < d → g (f i) (b (t+2*i+1)) = h i)
    (tail : ∀ i, d ≤ i → f i = h i) :
    Executes (scan test g) b t ⟨0,f⟩ (2*d+1) ⟨d,h⟩ := by
  have run (i k : Nat) (e : i+k = d) :
      Executes (scan test g) b (t+2*i) ⟨i,splice f h i⟩ (2*k+1) ⟨d,h⟩ := by
    induction k generalizing i with
    | zero =>
      have last : i = d := by omega
      subst i
      have endAt : splice f h d = h :=
        funext fun j => by unfold splice; split; rfl; exact tail _ (by omega)
      rw [endAt]
      apply loop_done
      change test (h d) = false
      rw [← tail d (Nat.le_refl d),stop]
    | succ k ih =>
      have hi : i < d := by omega
      have seen : (Head.mk i (splice f h i)).see = f i := by simp [Head.see,splice]
      have step := executes_one (x := ⟨i,splice f h i⟩) (t := t+2*i+1) (b := b) g .right
      have eq : (Head.mk i (splice f h i)).change (h i) .right =
          ⟨i+1,splice f h (i+1)⟩ := by
        unfold Head.change
        congr 1
        funext j
        by_cases y : j = i
        · simp [y,splice]
        · simp only [if_neg y,splice]
          simp only [show j < i+1 ↔ j < i by omega]
      rw [seen,write i hi,eq] at step
      rw [show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
      apply loop_more (by rw [seen,inside i hi]) step
      rw [show t+2*i+(1+1) = t+2*(i+1) by omega]
      exact ih _ (by omega)
  simpa [splice] using run 0 d (Nat.zero_add d)

def seek (test : A → Bool) := scan test (fun a _ => a)

theorem seek_right {test : A → Bool} {f : Nat → A}
    (inside : ∀ i, i < d → test (f i) = true)
    (stop : test (f d) = false) :
    Executes (seek test) b t ⟨0,f⟩ (2*d+1) ⟨d,f⟩ :=
  scan_right inside stop (fun _ _ => rfl) (fun _ _ => rfl)

end ThreeRows.Bounded.Tableau.TapeMachine.Block
