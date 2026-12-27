import Chart

/-!
A compact key for the two projected rows. The high part consists of
four-bit symbols: 1 through 5 stand for literal letters, 6 through 9
for variables, 10 terminates a row. The low 24 bits record the first
and last colors of the four variable images. Decoding is a convenience.
All uses of a proposed decoding are checked by re-encoding it.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

abbrev Symbol := Variable ⊕ Letter
abbrev Body := List (Pattern Letter)
abbrev Colors := Variable → Letter × Letter

def digit : Symbol → Nat
  | .inr x => x.val + 1
  | .inl v => v.val + 6

private theorem digit_range (x : Symbol) : 1 ≤ digit x ∧ digit x < 10 := by
  cases x <;> simp only [digit] <;> omega

private theorem digit_unique {x y : Symbol} (e : digit x = digit y) : x = y := by
  cases x <;> cases y <;> simp only [digit,Sum.inr.injEq,Sum.inl.injEq] at e ⊢
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

def symbols : Pattern Letter → Nat → Nat
  | [], tail => tail
  | x :: s, tail => digit x + 16 * symbols s tail

def signature : Body → Nat
  | [] => 0
  | s :: ss => symbols s (10 + 16 * signature ss)

private theorem symbols_row (s : Pattern Letter) (k : Nat) :
    0 < symbols s (10 + 16*k) := by
  cases s with
  | nil => rw [symbols]; omega
  | cons x s =>
    rw [symbols]
    have := digit_range x
    omega

private theorem symbol_inj {s t : Pattern Letter} {a b : Nat}
    (e : symbols s (10+16*a) = symbols t (10+16*b)) : s = t ∧ a = b := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rw [symbols,symbols] at e; exact ⟨rfl, by omega⟩
    | cons x t =>
      rw [symbols,symbols] at e
      have := digit_range x
      omega
  | cons x s ih =>
    cases t with
    | nil =>
      rw [symbols,symbols] at e
      have := digit_range x
      omega
    | cons y t =>
      rw [symbols,symbols] at e
      have hx := digit_range x
      have hy := digit_range y
      have eq := digit_unique (x:=x) (y:=y) (by omega)
      obtain ⟨u,v⟩ := ih (t:=t) (by omega)
      exact ⟨by rw [eq,u],v⟩

theorem signature_inj {s t : Body} (e : signature s = signature t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons p q => exact (Nat.ne_of_lt (symbols_row p (signature q)) e).elim
  | cons x s ih =>
    cases t with
    | nil => exact (Nat.ne_of_gt (symbols_row x (signature s)) e).elim
    | cons y t =>
      obtain ⟨a,b⟩ := symbol_inj (s:=x) (t:=y) (a:=signature s) (b:=signature t) e
      rw [a, ih b]

def parseToken (x : Nat) : Symbol :=
  if x < 6 then .inr ⟨(x-1)%5,Nat.mod_lt _ (by decide)⟩
  else .inl ⟨(x-6)%4,Nat.mod_lt _ (by decide)⟩

def parseBody : Nat → Nat → Body
  | 0,_ => []
  | fuel+1,n =>
    if n = 0 then [] else
    let x := n % 16
    let t := parseBody fuel (n / 16)
    if x = 10 then [] :: t else
    match t with
    | [] => [[parseToken x]]
    | p :: ps => (parseToken x :: p) :: ps

def pairKey (p : Letter × Letter) : Nat := p.1.val + 8*p.2.val

def colorKey (g : Colors) : Nat :=
  pairKey (g 0) + 64*(pairKey (g 1) + 64*(pairKey (g 2) + 64*pairKey (g 3)))

def packed (ps : Body) (g : Colors) : Nat :=
  colorKey g + 16777216 * signature ps

private theorem pair_limits (p : Letter × Letter) : pairKey p < 64 := by
  unfold pairKey
  omega

theorem color_limits (g : Colors) : colorKey g < 16777216 := by
  unfold colorKey
  have h0 := pair_limits (g 0)
  have h1 := pair_limits (g 1)
  have h2 := pair_limits (g 2)
  have h3 := pair_limits (g 3)
  omega

theorem packed_body (ps : Body) (g : Colors) : packed ps g / 16777216 = signature ps := by
  unfold packed
  have := color_limits g
  omega

theorem packed_color (ps : Body) (g : Colors) : packed ps g % 16777216 = colorKey g := by
  unfold packed
  have := color_limits g
  omega

def endpoint (b : Nat) (v : Variable) : Letter × Letter :=
  let m := b / (64 ^ v.val)
  (⟨(m % 8)%5,Nat.mod_lt _ (by decide)⟩,⟨(m / 8 % 8)%5,Nat.mod_lt _ (by decide)⟩)

private theorem endpoint_test (g : Colors) (v : Variable) :
    colorKey g / (64 ^ v.val) % 64 = pairKey (g v) := by
  have h0 := pair_limits (g 0)
  have h1 := pair_limits (g 1)
  have h2 := pair_limits (g 2)
  have h3 := pair_limits (g 3)
  have cases4 : ∀ a : Variable, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases cases4 v with rfl | rfl | rfl | rfl
  · change colorKey g / 1 % 64 = _
    unfold colorKey
    omega
  · change colorKey g / 64 % 64 = _
    unfold colorKey
    omega
  · change colorKey g / 4096 % 64 = _
    unfold colorKey
    omega
  · change colorKey g / 262144 % 64 = _
    unfold colorKey
    omega

theorem endpoints_correct (g : Colors) : endpoint (colorKey g) = g := by
  funext v
  have := endpoint_test g v
  unfold pairKey at this
  apply Prod.ext <;> apply Fin.ext <;> simp only [endpoint] <;> omega

def rowBody : Row Letter → Pattern Letter
  | .last u => u.map Sum.inr
  | .step u v r => u.map Sum.inr ++ Sum.inl v :: rowBody r

def assignments (R : Values) : Colors := fun v => ((R (v,false)).color,(R (v,true)).color)

private theorem literals (σ : Variable → List Letter) (s : List Letter) :
    instantiate σ (s.map Sum.inr) = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [instantiate,List.map_cons,List.flatMap_cons,Sum.elim_inr,List.singleton_append] at *
    rw [ih]

theorem instantiate_row (σ : Variable → List Letter) (r : Row Letter) :
    instantiate σ (rowBody r) = r.eval σ := by
  induction r with
  | last s => exact literals σ _
  | step t v r ih =>
    rw [rowBody,Row.eval]
    have e := literals σ t
    simp only [instantiate,List.flatMap_append,List.flatMap_cons,Sum.elim_inl,
      List.append_assoc] at ih e ⊢
    rw [ih,e]

def Colored (ps : Body) (g : Colors) (w : List Letter) : Prop :=
  ∃ σ, (∀ v, σ v ≠ [] ∧ [(g v).1] <+: σ v ∧ [(g v).2] <:+ σ v) ∧ SeenAll ps w σ

theorem Projected.colored {R : Values} {qs : List (Row Letter)} {w : List Letter}
    (h : Projected R qs w) : Colored (qs.map rowBody) (assignments R) w := by
  obtain ⟨σ,nz,inside⟩ := h
  refine ⟨σ,nz,?_⟩
  intro p mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  rw [instantiate_row]
  exact inside _ hq

#print axioms signature_inj
#print axioms endpoints_correct
#print axioms Projected.colored

end FormulaAvoidability.B5.Marked
