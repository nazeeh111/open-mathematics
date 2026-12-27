import Trials

/-!
A state consists of a finite pattern family and guards on each variable.
Only letters of a literal run are fixed. At a true realization every
variable occurring anywhere is assigned one nonempty word, and the
requirements on its two endpoints and its whole-word contexts hold.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

structure Instance (β : Type) where
  pats : List (Pattern β)
  req : Variable → Guard β

def Active (ps : List (Pattern β)) (v : Variable) : Prop :=
  ∃ p ∈ ps, Sum.inl v ∈ p

def SeenAll (ps : List (Pattern β)) (w : List β) (σ : Variable → List β) : Prop :=
  ∀ p ∈ ps, instantiate σ p <:+: w

def Realized (I : Instance β) (w : List β) : Prop :=
  ∃ σ, (∀ v, Active I.pats v → σ v ≠ [] ∧ (I.req v).Holds w (σ v)) ∧
    SeenAll I.pats w σ

theorem active_infix {ps : List (Pattern β)} {w : List β} {σ : Variable → List β}
    (seen : SeenAll ps w σ) {v : Variable} (ha : Active ps v) : σ v <:+: w := by
  obtain ⟨p,hp,mem⟩ := ha
  refine List.IsInfix.trans ?_ (seen _ hp)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  exact ⟨instantiate σ l, instantiate σ r,
    by simp only [instantiate, List.flatMap_append, List.flatMap_cons,
      Sum.elim_inl,List.append_assoc]⟩

def enabled (ps : List (Pattern β)) (v : Variable) :=
  ps.any (fun p => p.any (fun t => t.elim (fun i => i == v) (fun _ => false)))

theorem enabled_iff (ps : List (Pattern β)) (v : Variable) :
    enabled ps v = true ↔ Active ps v := by
  simp only [enabled,List.any_eq_true,Active]
  constructor
  · rintro ⟨p,hp,t,ht,e⟩
    cases t with
    | inl i =>
      have ev : i = v := eq_of_beq e
      exact ⟨p,hp,by rwa [← ev]⟩
    | inr => contradiction
  · rintro ⟨p,hp,ht⟩
    exact ⟨p,hp,_,ht,beq_self_eq_true _⟩

private def trim (ps : List (Pattern β)) (σ : Variable → List β) : Variable → List β :=
  fun v => if enabled ps v then σ v else []

private theorem seen_trim {ps : List (Pattern β)} {w : List β} {σ : Variable → List β}
    (h : SeenAll ps w σ) : SeenAll ps w (trim ps σ) := by
  intro p mem
  have e : instantiate (trim ps σ) p = instantiate σ p := by
    suffices ∀ q : Pattern β, q ⊆ p → instantiate (trim ps σ) q = instantiate σ q from
      this p (List.Subset.refl _)
    intro q
    induction q with
    | nil => exact fun _ => rfl
    | cons t q ih =>
      intro sub
      have eq := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [instantiate,List.flatMap_cons] at eq ⊢
      rw [eq]
      cases t with
      | inr => rfl
      | inl v =>
        have live : enabled ps v = true := (enabled_iff _ _).mpr ⟨p,mem,sub List.mem_cons_self⟩
        simp [trim,live]
  rw [e]
  exact h p mem

structure Machine (β : Type) where
  m : Letter → List β
  cfg : Alphabet β
  B : Board β
  k : Nat
  table : Guard β → Domain

variable {E : Machine β} {I : Instance β}

structure Correct [DecidableEq β] (E : Machine β) : Prop where
  nonempty : ∀ x, E.m x ≠ []
  sync : Synchronizes E.m E.cfg
  cap : Contains E.m E.k E.B
  table : ∀ g, E.table g = domains E.m E.cfg E.B E.k g

def flatDomain (B : Board β) : Domain := ⟨[⟨0,B.blank⟩],[],[]⟩

def Machine.options (E : Machine β) (I : Instance β) (v : Variable) : Domain :=
  if enabled I.pats v then E.table (I.req v) else flatDomain E.B

def palette (B : Board β) (D : Variable → Domain) (live : Vars) (z : Slot) : List Event :=
  if live z.1 then
    if z.2 then (D z.1).last else (D z.1).first
  else if z.2 then [⟨0,B.blank⟩] else (D z.1).frozen

def mode (c : Variable → Carrier β) : Vars := fun v => (c v).live

def compiled (B : Board β) (live : Vars) (ps : List (Pattern β)) : List (Row Part) :=
  ps.map (compile B live)

/-- The realized rows of the previous stage and the guarded decoded
values. A variable which has been frozen no longer occurs in a row. -/
inductive Images (B : Board β) (m : Letter → List β) (R : Values) :
    List (Row Part) → List (Row Letter) → Prop
  | nil : Images B m R [] []
  | cons {p q ps qs} (step : Projects (edgeOf B m R) none p q)
      (rest : Images B m R ps qs) : Images B m R (p :: ps) (q :: qs)

def FromStage (E : Machine β) (rows : List (Row Part)) (R : Values)
    (w : List Letter) : Prop :=
  ∃ qs σ, Images E.B E.m R rows qs ∧
    (∀ v, σ v ≠ [] ∧ [(R (v,false)).color] <+: σ v ∧ [(R (v,true)).color] <:+ σ v) ∧
    ∀ q ∈ qs, Row.eval σ q <:+: w

private theorem fill_belongs {D : Variable → Domain} {B : Board β} {m : Letter → List β}
    {c : Variable → Carrier β} (ok : ∀ v, (D v).admits (c v) B m) :
    Belongs (fill B m c) (palette B D (mode c)) := by
  rintro ⟨v,b⟩
  have h := ok v
  simp only [Domain.admits] at h
  unfold palette
  cases e : (c v).live <;> cases b <;> simp [mode,e,fill] at h ⊢
  · exact h.1
  · exact h.2
  · exact h.1
  · exact h.2

private theorem project_all {ps : List (Pattern β)} {n : Nat} {c : Variable → Carrier β}
    {σ : Variable → List β} [DecidableEq β] (valid : Correct E)
    (fits : ∀ v, (c v).FitsOne E.m E.cfg (σ v))
    (seen : SeenAll ps (apply E.m (iterate n)) σ) :
    FromStage E (compiled E.B (mode c) ps) (fill E.B E.m c) (iterate n) := by
  let R := fill E.B E.m c
  let τ := decode (fun v => (c v).body)
  have fit : Fits E.m E.cfg σ (fun v => (c v).shape) (fun v => (c v).body) :=
    fun v => (fits v).fit
  have first (v) := (fits v).first
  have head (v) : before E.m R v <+: (c v).body := by
    unfold before R
    rw [fill_head]
    exact (fits v).front
  have foot (v) : after E.m R v <:+ (c v).body := by
    unfold after R
    rw [fill_foot]
    exact (fits v).back
  have lift {ps : List (Pattern β)} (h : SeenAll ps (apply E.m (iterate n)) σ) :
      ∃ qs, Images E.B E.m R (compiled E.B (mode c) ps) qs ∧
        ∀ q ∈ qs, Row.eval τ q <:+: iterate n := by
    induction ps with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons p ps ih =>
      obtain ⟨qs,ls,all⟩ := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq))
      obtain ⟨q,hq,eq⟩ := project_occurrence valid.nonempty fit first head foot
        (h _ List.mem_cons_self)
      refine ⟨q :: qs,.cons ((compile_encodes valid.nonempty E.B c p).project hq) ls,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact eq
      · exact all r hr
  obtain ⟨qs,ls,all⟩ := lift seen
  refine ⟨qs,τ,ls,?_,all⟩
  intro v
  rw [fill_head,fill_foot]
  exact ⟨(fits v).first.nonempty,(fits v).head,(fits v).foot⟩

theorem descends [DecidableEq β] (valid : Correct E) {n : Nat}
    (h : Realized I (apply E.m (iterate n))) :
    ∃ live R, Belongs R (palette E.B (E.options I) live) ∧
      FromStage E (compiled E.B live I.pats) R (iterate n) := by
  obtain ⟨σ,guards,seen⟩ := h
  have sel (v : Variable) :
      ∃ c, c.FitsOne E.m E.cfg (trim I.pats σ v) ∧ (E.options I v).admits c E.B E.m := by
    by_cases active : enabled I.pats v = true
    · rw [trim, if_pos active, Machine.options, if_pos active, valid.table]
      have live := (enabled_iff _ _).mp active
      exact select_carrier valid.nonempty valid.sync valid.cap (guards v live).2
        (guards v live).1 (suitable_of_stage (active_infix seen live))
    · rw [trim, if_neg active, Machine.options, if_neg active]
      exact ⟨Carrier.fixed E.m [],Carrier.fixed_ok valid.nonempty _ _,List.mem_cons_self,rfl⟩
  let c (v) := (sel v).choose
  have hc (v) := (sel v).choose_spec
  exact ⟨mode c,fill E.B E.m c,fill_belongs (fun v => (hc v).2),
    project_all valid (fun v => (hc v).1) (seen_trim seen)⟩

#print axioms descends

end FormulaAvoidability.B5.Marked
