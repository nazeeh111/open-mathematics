import Direct.CompareSelect

/-! Conflict of two prefix cells forces distinct signed witnesses. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]
variable {L : Type} [Fintype L]

/-- A leaf in one trial is described by its partial assignment.
Its witnessing extension X may extend all the way to the end of the
chain and use arbitrary exterior bits. -/
structure Mark (I : Type) where
  pins : Finset I
  values : Input I
  label : Bool
  cert : Finset I
  extension : Finset I
  last : I

def Mark.sound (m : Mark I) (f : Labels I) (K : Bool → ListOf I) : Prop :=
  Trace f K m.label m.cert m.extension m.last ∧
  (∀ i ∈ m.pins, observed K i m.last) ∧
  ∀ i ∈ m.pins, m.values i = favorable m.label m.extension i

def signature (m : Mark I) := (m.label,m.cert)

def disagree (m n : Mark I) :=
  ∃ i ∈ m.pins, i ∈ n.pins ∧ m.values i ≠ n.values i

theorem distinguish {f : Labels I} {K : Bool → ListOf I} (up : Monotone f)
    (ok : ∀ b, closed (phase f b) (K b))
    {m n : Mark I} (a : m.sound f K) (b : n.sound f K)
    (d : disagree m n) : signature m ≠ signature n := by
  intro eq
  rcases m with ⟨p,x,c,t,X,j⟩
  rcases n with ⟨q,y,c',t',Y,k⟩
  obtain ⟨hc,ht⟩ := Prod.mk.inj eq
  dsimp only at hc ht
  subst c'
  subst t'
  obtain ⟨i,u,v,ne⟩ := d
  exact ne ((a.2.2 _ u).trans
    ((cross_pin a.1 b.1 up (ok c) (a.2.1 i u) (b.2.1 i v)).trans (b.2.2 _ v).symm))

theorem chain_bound {f : Labels I} {K : Bool → ListOf I} (up : Monotone f)
    (ok : ∀ b, closed (phase f b) (K b))
    (rows : L → Mark I) (live : ∀ r, (rows r).sound f K)
    (apart : ∀ r s, r ≠ s → disagree (rows r) (rows s)) :
    Fintype.card L ≤ (terms f).card := by
  rw [← card_univ]
  apply card_le_card_of_injOn (fun r => signature (rows r))
  · intro r _
    exact mem_filter.mpr ⟨mem_univ _,(live r).1.term⟩
  intro r _ s _ same
  by_contra ne
  exact distinguish up ok (live r) (live s) (apart _ _ ne) same

theorem ordinary_bound {f : Labels I} {K : Bool → ListOf I} (up : Monotone f)
    (ok : ∀ b, closed (phase f b) (K b))
    (rows : L → Mark I) (live : ∀ r, (rows r).sound f K)
    (apart : ∀ r s, r ≠ s → disagree (rows r) (rows s))
    {t : DT I} (tree : realizes t f) : Fintype.card L ≤ t.leaves :=
  (chain_bound up ok rows live apart).trans (terms_bound tree)

end Direct.Compare
