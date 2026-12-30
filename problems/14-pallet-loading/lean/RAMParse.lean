import RAMGeometry

/-! The parser consumes two bits per symbol. It charges the entire
tail even for the forbidden pair 11. Failed parsing and early length
rejection are included in the same specification. -/

namespace PalletLoading.Waste.RAM.Scan
open Word

variable {A B a b n i K : ℕ} {r : Outcome} {code : List Bool}

def token : Trace := Trace.row 16 [0,1,2]

def decode : List Bool → Option (List Letter) × Trace
  | [] => (some [],token)
  | [_] => (none,token)
  | a::b::tail =>
    let d := decode tail
    let w := match a,b with
      | false,false => d.1.map (.tall :: ·)
      | false,true => d.1.map (.wide :: ·)
      | true,false => d.1.map (.hole :: ·)
      | true,true => none
    (w,token.join d.2)

theorem decode_eq : ∀ v, (decode v).1=parse v
  | [] => rfl
  | [p] => by cases p <;> rfl
  | p::q::t => by cases p <;> cases q <;> simp only [decode,parse,decode_eq t]

theorem decode_cost : ∀ v : List Bool,
    (decode v).2.steps≤16*(v.length+1) ∧ (decode v).2.peak≤2
  | [] => by decide
  | [_] => ⟨by change 16≤16*(1+1); decide,le_rfl⟩
  | p::q::t => by
    obtain ⟨u,v⟩ := decode_cost t
    change 16+(decode t).2.steps≤16*(t.length+1+1+1) ∧ max 2 (decode t).2.peak≤2
    omega

private theorem length {w : List Letter} (v : List Bool) (ok : parse v=some w) :
    w.length≤v.length := by
  match v with
  | [] =>
    simp only [parse,Option.some.injEq] at ok
    rw [← ok]
    exact le_rfl
  | [p] => cases p <;> simp [parse] at ok
  | p::q::tail =>
    cases e : parse tail with
    | none => cases p <;> cases q <;> simp [parse,e] at ok
    | some u =>
      have len := length tail e
      cases p <;> cases q <;> simp [parse,e] at ok <;> subst w <;>
        simp only [List.length_cons] <;> omega
termination_by v.length

def choose (K : ℕ) (r : Outcome) : Option (List Letter) → Bool × Trace
  | none => (false,light K 0)
  | some w => dispatch K w r

def check (K : ℕ) (r : Outcome) (code : List Bool) : Bool × Trace :=
  let d := decode code
  let u := choose K r d.1
  let sizes := Trace.row (8*(code.length+1)) [code.length,2]
  (u.1,(d.2.join sizes).join u.2)

theorem check_eq (A B a b n : ℕ) (code : List Bool) :
    let g := check (parameter A B a b n) (kernel A B a b n) code
    g.1=verify A B a b n code ∧
    g.2.steps≤24*(code.length+1)+24+8*(Quick.inspect A B a b n code).2 := by
  have low := (decode_cost code).1
  rw [← Quick.inspect_eq]
  unfold check Quick.inspect
  dsimp only
  rw [decode_eq]
  cases parse code with
  | none =>
    refine ⟨rfl,?_⟩
    change (decode code).2.steps+8*(code.length+1)+24≤24*(code.length+1)+24+8*0
    omega
  | some w =>
    let k := parameter A B a b n
    let p := kernel A B a b n
    obtain ⟨u,h⟩ := dispatch_eq k w p
    refine ⟨u,?_⟩
    change (decode code).2.steps+8*(code.length+1)+(dispatch k w p).2.steps≤
      24*(code.length+1)+24+8*(Quick.measured k w p).2
    omega

theorem check_peak (pos : 0<i) (bound : Fits i (mag r)) (hk : Fits i K)
    (hw : Fits i code.length) : Fits (8*(i+1)) (check K r code).2.peak := by
  have two : Fits (8*(i+1)) 2 := (show Fits 2 2 by decide).up (by omega)
  unfold check
  dsimp only
  refine Trace.join_bound (Trace.join_bound (two.down (decode_cost code).2) ?_) ?_
  · refine Trace.row_bound ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨hw.up (by omega),two⟩
  · rw [decode_eq]
    cases h : parse code with
    | none => exact light_peak pos hk (nil_fit _)
    | some w => exact dispatch_peak pos bound hk (hw.down (length code h))

#print axioms decode_eq
#print axioms decode_cost
#print axioms check_eq
#print axioms check_peak
end PalletLoading.Waste.RAM.Scan
