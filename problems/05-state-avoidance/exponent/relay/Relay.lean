import Barrier
import Structure

namespace IntervalAvoidance.Relay
open StateAvoidance

def low (t : Layout) := t.B+t.p-t.m

theorem endpoints (t : Layout) : 0 < low t ∧ low t < t.B ∧ t.B < t.D ∧
    low t+t.m=t.B+t.p := by
  have := t.mass
  have := t.size
  have := t.hp
  unfold low
  omega

variable {S : Type} (t : Layout)

theorem gval {i : Nat} (hi : i < t.D) : (t.G i).val=t.L+i :=
  t.lab_lt (by have := t.hn; omega)

theorem oval {i : Nat} (hi : i < t.D) : (t.O i).val=t.L+t.D+i :=
  t.lab_lt (by have := t.hn; omega)

theorem cval : (t.C 0).val=0 := t.lab_lt t.size.2.2.2

theorem neqG {i : Nat} (hi : i<t.D) : t.C 0 ≠ t.G i := by
  intro e
  have a := congrArg Fin.val e
  rw [cval,gval _ hi] at a
  have := t.one
  omega

theorem neqO {i : Nat} (hi : i<t.D) : t.C 0 ≠ t.O i := by
  intro e
  have a := congrArg Fin.val e
  rw [cval,oval _ hi] at a
  have := t.one
  omega

theorem diff {i j : Nat} (hi : i<t.D) (hj : j<t.D) : t.O i ≠ t.G j := by
  intro e
  have a := congrArg Fin.val e
  rw [oval _ hi,gval _ hj] at a
  omega

theorem injG {i j : Nat} (hi : i<t.D) (hj : j<t.D) (e : t.G i = t.G j) : i=j := by
  have a := congrArg Fin.val e
  rw [gval _ hi,gval _ hj] at a
  omega

theorem injO {i j : Nat} (hi : i<t.D) (hj : j<t.D) (e : t.O i = t.O j) : i=j := by
  have a := congrArg Fin.val e
  rw [oval _ hi,oval _ hj] at a
  omega

variable (δ : S → Fin 2 → S) (ι : t.St → S) (cut : Nat) (dst : S)

structure Patch : Prop where
  chain : t.L=1
  endpoint : cut=low t ∨ cut=t.B
  inj : ∀ x y, ι x = ι y → x=y
  law : ∀ x l, δ (ι x) l =
    if l=a ∧ x=t.G cut then dst else ι (t.step x l)

namespace Patch
variable {t δ ι cut dst} (P : Patch t δ ι cut dst)
include P

theorem valid : 0 < cut ∧ cut < t.D ∧ t.active cut := by
  have := endpoints t
  have := P.endpoint
  unfold Layout.active
  omega

theorem rotate (x : t.St) (u : Nat) :
    run δ (ι x) (clock u)=ι (t.go x (clock u)) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show clock (u+1)=clock u++[b] from List.replicate_succ', t.app]
    change run δ _ (_++_) = _
    unfold run at *
    rw [List.foldl_append,ih]
    change δ (ι _) b = _
    rw [P.law,if_neg (by intro h; exact (by decide : b≠a) h.1)]
    rfl

theorem apply_gate (x : t.St) (u : Nat) :
    run δ (ι x) (block u) =
      if t.go x (clock u) = t.G cut then dst else ι (t.go x (block u)) := by
  rw [t.gate]
  have a : run δ (ι x) (block u)=δ (run δ (ι x) (clock u)) IntervalAvoidance.a :=
    List.foldl_append
  rw [a,P.rotate,P.law]
  simp

theorem guard (u : Nat) :
    run δ (ι (t.G 0)) (block u) =
      if u%t.D=cut then dst else ι (if t.active (u%t.D) then t.O 0 else t.C 0) := by
  rw [P.apply_gate,t.guard_clock t.period,Nat.zero_add,t.guard_block]
  have test : t.G (u%t.D) = t.G cut ↔ u%t.D=cut :=
    ⟨injG t (Nat.mod_lt _ t.period) P.valid.2.1,congrArg _⟩
  simp only [test]

theorem channel : Channel δ t (ι (t.C 0)) (fun i => ι (t.G i)) (fun i => ι (t.O i)) := by
  have sz := t.size
  have hc := P.valid.2.1
  constructor
  · intro u
    rw [P.rotate,t.chain_clock t.one]
  · intro u
    rw [P.apply_gate,t.chain_clock t.one,if_neg (neqG t hc),t.chain_block t.one]
    rw [show 0+1=t.L by have := P.chain; omega,t.end_chain]
  · intro u
    rw [P.rotate,t.guard_clock t.period,Nat.zero_add]
  · intro u h
    rw [P.guard,if_neg (show u%t.D ≠ cut from
      fun e => h (e.symm ▸ P.valid.2.2)),if_neg h]
  · intro u h h₁ h₂
    have e := P.endpoint
    have := endpoints t
    rw [P.guard,if_neg (by omega : u%t.D ≠ cut),if_pos h]
  · intro u i hi
    rw [P.apply_gate,t.outer_clock (by omega),if_neg
      (diff t (Nat.mod_lt _ t.period) hc),t.outer_block hi]
    unfold Layout.outer
    cases t.read (u%t.D+i) <;> rfl
  · intro i j hi hj eq
    exact injO t (by omega) (by omega) (P.inj _ _ eq)

theorem fixed {i : Nat} (hi : i < t.m) : δ (ι (t.O i)) a = ι (t.O i) := by
  have s := P.channel.pushO 0 i hi
  rw [Nat.zero_mod,t.early t.size.1 hi,Nat.zero_add,Nat.mod_eq_of_lt hi] at s
  exact s

theorem coreQ : δ (ι (t.G 0)) a = ι (t.C 0) :=
  P.channel.returnQ 0 (by rw [Nat.zero_mod]; exact t.short_off t.size.1)

theorem lower (v : Word) (miss : Avoids δ (ι (t.C 0)) v) : t.p*t.fee ≤ v.length := by
  apply Nat.le_of_not_gt
  intro h
  have initial : Channel.Full δ t (ι (t.C 0)) (fun i => ι (t.G i))
      (fun i => ι (t.O i)) (fun _ => True) [] 0 :=
    ⟨⟨_,trivial,rfl⟩,⟨_,trivial,rfl⟩,fun _ => ⟨0,Nat.le_refl _,_,trivial,rfl⟩⟩
  obtain ⟨⟨x,_,eq⟩,_⟩ := P.channel.core initial v (by simpa using h)
  exact miss x eq

end Patch

abbrev Pair (s t : Layout) := Sum s.St t.St

variable (s : Layout)

def step : Pair s t → Fin 2 → Pair s t
| .inl x, l => if l=a ∧ x=s.G s.B then .inr (t.C 0) else .inl (s.step x l)
| .inr x, l => if l=a ∧ x=t.G (low t) then .inl (s.C 0) else .inr (t.step x l)

def R (x : Pair s t) := ∃ y, step t s y a = x

theorem patch0 (hs : s.L=1) :
    Patch s (step t s) Sum.inl s.B (Sum.inr (t.C 0)) :=
  ⟨hs,Or.inr rfl,fun _ _ e => Sum.inl.inj e,by intros; rfl⟩

theorem patch1 (ht : t.L=1) :
    Patch t (step t s) Sum.inr (low t) (Sum.inl (s.C 0)) :=
  ⟨ht,Or.inl rfl,fun _ _ e => Sum.inr.inj e,by intros; rfl⟩

theorem frame (ht : t.L=1) :
    Channel.OnGate t (.inr (t.C 0)) (fun i => .inr (t.G i)) (fun i => .inr (t.O i))
      (R t s) := by
  have P := patch1 t s ht
  refine ⟨⟨_,P.coreQ⟩,⟨Sum.inr (t.C 0),P.channel.advance 0⟩,fun i hi => ⟨_,P.fixed hi⟩,?_⟩
  intro i hi mr
  obtain ⟨x,hx⟩ := mr
  cases x with
  | inl x =>
    simp only [step] at hx
    split at hx
    · exact False.elim (neqG t hi (Sum.inr.inj hx))
    · contradiction
  | inr x =>
    simp only [step] at hx
    split at hx
    · contradiction
    have e := Sum.inr.inj hx
    rcases t.gate_image x with ⟨j,hj,tj⟩|⟨j,hj,tj⟩
    · by_cases a : j=t.L
      · rw [tj,a,t.end_chain] at e
        exact (injG t t.period hi e).symm
      have e0 : j=0 := by omega
      rw [tj,e0] at e
      exact False.elim (neqG t hi e)
    · rw [tj] at e
      have := t.size
      exact False.elim (diff t (by omega) hi e)

def suffix := a::block (low t)

theorem enters (ht : t.L=1) :
    run (step t s) (.inr (t.C 0)) (suffix t) = .inl (s.C 0) := by
  have P := patch1 t s ht
  have g : step t s (.inr (t.C 0)) a = .inr (t.G 0) := P.channel.advance 0
  change run _ (step t s (.inr (t.C 0)) a) (block (low t)) = _
  rw [g,P.guard,Nat.mod_eq_of_lt P.valid.2.1,if_pos rfl]

theorem barrier (ht : t.L=1) {T : List (Pair s t)} {vs : List Word}
    (test : ∀ x, R t s x → (x ∈ T ↔ run (step t s) x (suffix t) = .inl (s.C 0)))
    (d : Channel.Descent (step t s) (R t s) T vs) :
    ∃ v ∈ vs, t.p*t.fee ≤ (T.length-1)*t.fee + v.length := by
  have meet := (test _ (frame t s ht).chain).mpr (enters t s ht)
  exact (patch1 t s ht).channel.obstruction (frame t s ht) d (Or.inl meet)

end IntervalAvoidance.Relay

#print axioms IntervalAvoidance.Relay.Patch.lower
#print axioms IntervalAvoidance.Relay.barrier
