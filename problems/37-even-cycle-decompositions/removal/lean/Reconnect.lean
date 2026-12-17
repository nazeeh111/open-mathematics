import Std

/-! Cuts of arbitrary finite edge lists. Repetitions represent distinct edges. -/
namespace Removal
variable {V : Type}
abbrev Edge (V : Type) := V × V
abbrev Shore (V : Type) := V → Bool

def cost (x : Shore V) (e : Edge V) : Nat :=
  if x e.1 = x e.2 then 0 else 1

def cut (x : Shore V) : List (Edge V) → Nat
  | [] => 0
  | e :: es => cost x e + cut x es

@[simp] theorem cut_append (x : Shore V) (A B : List (Edge V)) :
    cut x (A ++ B) = cut x A + cut x B := by
  induction A with
  | nil => simp [cut]
  | cons e es ih => simp [cut, ih, Nat.add_assoc]

def Proper (x : Shore V) : Prop := ∃ a b, x a ≠ x b

def Four (E : List (Edge V)) : Prop :=
  ∀ x, Proper x → 4 ≤ cut x E

def Even (E : List (Edge V)) : Prop :=
  ∀ x, cut x E % 2 = 0

def diff (x y : Shore V) : Shore V := fun v => x v && !(y v)

def diag (x y : Shore V) (e : Edge V) : Nat :=
  if x e.1 = y e.1 ∧ x e.2 = y e.2 ∧ x e.1 ≠ x e.2 then 1 else 0

def diagonals (x y : Shore V) : List (Edge V) → Nat
  | [] => 0
  | e :: es => diag x y e + diagonals x y es

theorem differenceFormula (x y : Shore V) (G : List (Edge V)) :
    cut x G + cut y G =
       cut (diff x y) G + cut (diff y x) G + 2 * diagonals x y G := by
  induction G with
  | nil => rfl
  | cons e es ih =>
    have one : cost x e + cost y e =
        cost (diff x y) e + cost (diff y x) e + 2 * diag x y e := by
      unfold cost diff diag
      cases x e.1 <;> cases y e.1 <;> cases x e.2 <;> cases y e.2 <;> decide
    simp only [cut, diagonals]
    omega

theorem sharedFour (e f : Edge V) (rest : List (Edge V))
    (con : Four (e :: f :: rest)) (x y : Shore V)
    (cx : cut x (e :: f :: rest) = 4)
    (cy : cut y (e :: f :: rest) = 4)
    (a : x e.1 ≠ x e.2) (b : y e.1 ≠ y e.2)
    (c : x f.1 ≠ x f.2) (d : y f.1 ≠ y f.2) :
    (x e.1 = x f.1 ↔ y e.1 = y f.1) := by
  apply Classical.byContradiction
  intro bad
  have opposite : x e.1 = y e.1 ∨ x f.1 = y f.1 := by
    revert bad
    cases x e.1 <;> cases y e.1 <;> cases x f.1 <;> cases y f.1 <;> decide
  have diverge : x e.1 ≠ y e.1 ∨ x f.1 ≠ y f.1 := by
    revert bad
    cases x e.1 <;> cases y e.1 <;> cases x f.1 <;> cases y f.1 <;> decide
  have nonzero (g : Edge V) (u : x g.1 ≠ x g.2) (v : y g.1 ≠ y g.2)
      (w : x g.1 = y g.1) : diag x y g = 1 := by
    unfold diag
    revert u v w
    cases x g.1 <;> cases x g.2 <;> cases y g.1 <;> cases y g.2 <;> decide
  have proper (g : Edge V) (u : x g.1 ≠ x g.2) (v : y g.1 ≠ y g.2)
      (w : x g.1 ≠ y g.1) : Proper (diff x y) ∧ Proper (diff y x) := by
    refine ⟨⟨g.1,g.2,?_⟩,⟨g.1,g.2,?_⟩⟩ <;> unfold diff <;> revert u v w <;>
      cases x g.1 <;> cases x g.2 <;> cases y g.1 <;> cases y g.2 <;> decide
  have h := diverge.elim (proper e a b) (proper f c d)
  have p := con _ h.1
  have q := con _ h.2
  have t := differenceFormula x y (e :: f :: rest)
  rw [cx,cy] at t
  simp only [diagonals] at t
  rcases opposite with k | k
  · have := nonzero e a b k
    omega
  · have := nonzero f c d k
    omega

def reconnect (e f : Edge V) (side : Bool) : Edge V × Edge V :=
  if side then ((e.1, f.2),(e.2,f.1)) else ((e.1,f.1),(e.2,f.2))

theorem pairCost (e f : Edge V) (x : Shore V) (side : Bool) :
    let r := reconnect e f side
    let c := cost x e + cost x f
    let d := cost x r.1 + cost x r.2
    d ≥ c ∨ (c = 2 ∧ d = 0 ∧ (side = true ↔ x e.1 ≠ x f.1)) := by
  unfold reconnect cost
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    cases x e.1 <;> cases x e.2 <;> cases x f.1 <;> cases x f.2 <;> decide

/-- Reconnect two edges on one of the two cross pairings. -/
theorem someReconnection (e f : Edge V) (rest : List (Edge V))
    (con : Four (e :: f :: rest)) (even : Even (e :: f :: rest)) :
    ∃ side, let r := reconnect e f side
            Four (r.1 :: r.2 :: rest) := by
  have witness (s : Bool) (bad : ¬ Four ((reconnect e f s).1 :: (reconnect e f s).2 :: rest)) :
      ∃ x, cut x (e :: f :: rest) = 4 ∧ x e.1 ≠ x e.2 ∧ x f.1 ≠ x f.2 ∧
           (s = true ↔ x e.1 ≠ x f.1) := by
    unfold Four at bad
    obtain ⟨x,fail⟩ := Classical.not_forall.mp bad
    obtain ⟨g,k⟩ := Classical.not_imp.mp fail
    have l := con x g
    have h := even x
    have pc := pairCost e f x s
    have ec : cost x e = 1 ↔ x e.1 ≠ x e.2 := by simp [cost]
    have fc : cost x f = 1 ↔ x f.1 ≠ x f.2 := by simp [cost]
    have a : cost x e ≤ 1 := by unfold cost; split <;> decide
    have b : cost x f ≤ 1 := by unfold cost; split <;> decide
    refine ⟨x,?_⟩
    simp only [cut] at *
    rcases pc with h' | ⟨h₁,h₂,h₃⟩
    · omega
    · exact ⟨by omega,ec.mp (by omega),fc.mp (by omega),h₃⟩
  by_cases keep : Four ((reconnect e f true).1 :: (reconnect e f true).2 :: rest)
  · exact ⟨true,keep⟩
  obtain ⟨x,hx,a,b,c⟩ := witness true keep
  refine ⟨false,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,hy,d,g,h⟩ := witness false bad
  have k := sharedFour e f rest con x y hx hy a d b g
  exact Bool.false_ne_true (h.mpr (fun e' => c.mp rfl (k.mpr e')))

end Removal
