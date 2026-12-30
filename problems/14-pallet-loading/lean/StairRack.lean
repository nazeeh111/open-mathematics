import StairTrace
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.SplitIfs

/-! A finite list of projected grids for a slicing tree. The two
children keep their row indices at a vertical cut. At a horizontal
cut shift the upper child by the height of the lower one. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

structure Rack (d W H k l : ℕ) where
  I : Type
  S : Finset I
  T : Finset I
  B : I → Band
  dis : Disjoint S T
  hor : (∑ i ∈ S, (B i).mass)=k
  ver : (∑ i ∈ T, (B i).mass)=l
  first : ∀ i ∈ S, (B i).high d≤H
  second : ∀ i ∈ T, (B i).high (d+1)≤H
  limit : ∀ t, d*active S B d t+(d-1)*active T B (d+1) t≤W

namespace Rack
variable {ι κ : Type} {d W H U V k l K L : ℕ}

def cost (P : Rack d W H k l) (t : ℕ) :=
  d*active P.S P.B d t+(d-1)*active P.T P.B (d+1) t

theorem trace (P : Rack d W (height d) k l) :
    Trace W d d (d-1) k l P.S P.T P.B :=
  ⟨P.dis,P.hor,P.ver,P.first,P.second,P.limit⟩

private theorem pair_sum (A : Finset ι) (B : Finset κ) (f : ι ⊕ κ → ℕ) :
    (∑ i ∈ A.disjSum B, f i)=(∑ i ∈ A, f (.inl i))+(∑ j ∈ B, f (.inr j)) := by
  classical
  let x := (Sum.inl : ι → ι ⊕ κ)
  let y := (Sum.inr : κ → ι ⊕ κ)
  have xi : Function.Injective x := fun _ _ h => Sum.inl.inj h
  have yi : Function.Injective y := fun _ _ h => Sum.inr.inj h
  have eq : A.disjSum B=A.image x ∪ B.image y := by
    ext z
    cases z <;> simp [x,y]
  have dis : Disjoint (A.image x) (B.image y) := by
    rw [disjoint_left]
    rintro (i|j) <;> simp [x,y]
  rw [eq,sum_union dis,sum_image xi.injOn,sum_image yi.injOn]

private def shifted (e : ℕ) (b : Band) := {b with low:=b.low+e}

private theorem activity (S : Finset ι) (B : ι → Band) (e s t : ℕ) :
    active S (shifted e ∘ B) s t=if e≤t then active S B s (t-e) else 0 := by
  unfold active
  split
  · apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,shifted,Band.load,Band.high]
    split_ifs <;> omega
  · apply sum_eq_zero
    intro i _
    exact if_neg (by simp only [Function.comp_apply,shifted]; omega)

private theorem combined (P : Rack d W H k l) (Q : Rack d U V K L) (e t : ℕ) :
    let C := P.S.disjSum Q.S
    let D := P.T.disjSum Q.T
    let B := Sum.elim P.B (shifted e ∘ Q.B)
    d*active C B d t+(d-1)*active D B (d+1) t=
      P.cost t+(if e≤t then Q.cost (t-e) else 0) := by
  dsimp only
  unfold active cost
  rw [pair_sum,pair_sum]
  simp only [Sum.elim_inl,Sum.elim_inr]
  change d*(active P.S P.B d t+active Q.S (shifted e ∘ Q.B) d t)+
    (d-1)*(active P.T P.B (d+1) t+active Q.T (shifted e ∘ Q.B) (d+1) t)=_
  rw [activity,activity]
  split <;> ring

private def merge (P : Rack d W H k l) (Q : Rack d U V K L)
    (e X Y : ℕ) (h : H≤Y) (v : V+e≤Y)
    (fit : ∀ t, P.cost t+(if e≤t then Q.cost (t-e) else 0)≤X) :
    Rack d X Y (k+K) (l+L) where
  I := P.I ⊕ Q.I
  S := P.S.disjSum Q.S
  T := P.T.disjSum Q.T
  B := Sum.elim P.B (shifted e ∘ Q.B)
  dis := by
    rw [disjoint_left]
    rintro (i|j)
    · simp only [inl_mem_disjSum]
      exact fun x => (disjoint_left.mp P.dis) x
    · simp only [inr_mem_disjSum]
      exact fun x => (disjoint_left.mp Q.dis) x
  hor := by
    rw [pair_sum]
    exact congrArg₂ Nat.add P.hor Q.hor
  ver := by
    rw [pair_sum]
    exact congrArg₂ Nat.add P.ver Q.ver
  first := by
    rintro (i|j) x
    · exact (P.first i (inl_mem_disjSum.mp x)).trans h
    · have inside := Q.first j (inr_mem_disjSum.mp x)
      simp only [Sum.elim_inr,Function.comp_apply,shifted,Band.high] at inside ⊢
      omega
  second := by
    rintro (i|j) x
    · exact (P.second i (inl_mem_disjSum.mp x)).trans h
    · have inside := Q.second j (inr_mem_disjSum.mp x)
      simp only [Sum.elim_inr,Function.comp_apply,shifted,Band.high] at inside ⊢
      omega
  limit := fun t => (combined P Q e t).trans_le (fit t)

theorem outside (P : Rack d W H k l) {t : ℕ} (h : H≤t) : P.cost t=0 := by
  have empty {S : Finset P.I} {s : ℕ} (f : ∀ i ∈ S, (P.B i).high s≤H) :
      active S P.B s t=0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun a => not_lt_of_ge ((f i hi).trans h) a.2)
  rw [cost,empty P.first,empty P.second]
  simp

def beside (P : Rack d W H k l) (Q : Rack d U H K L) : Rack d (W+U) H (k+K) (l+L) :=
  merge P Q 0 (W+U) H le_rfl le_rfl (by
    intro t
    rw [if_pos (Nat.zero_le _),Nat.sub_zero]
    exact Nat.add_le_add (P.limit t) (Q.limit t))

def above (P : Rack d W H k l) (Q : Rack d W V K L) : Rack d W (H+V) (k+K) (l+L) :=
  merge P Q H W (H+V) (Nat.le_add_right _ _) (add_comm _ _).le (by
    intro t
    split
    · rename_i h
      rw [P.outside h,zero_add]
      exact Q.limit _
    · rw [add_zero]
      exact P.limit _)

theorem beside_eq (P : Rack d W H k l) (Q : Rack d U H K L) (t) :
    (P.beside Q).cost t=P.cost t+Q.cost t := by
  simpa only [if_pos (Nat.zero_le t),Nat.sub_zero] using combined P Q 0 t

theorem bottom (P : Rack d W H k l) (Q : Rack d W V K L) {t} (low : t<H) :
    (P.above Q).cost t=P.cost t := by
  simpa only [if_neg (not_le.mpr low),add_zero] using combined P Q H t

theorem top (P : Rack d W H k l) (Q : Rack d W V K L) {t} (high : H≤t) :
    (P.above Q).cost t=Q.cost (t-H) := by
  simpa only [if_pos high,P.outside high,zero_add] using combined P Q H t

#print axioms trace
#print axioms beside_eq
#print axioms bottom
#print axioms top
end Rack
end PalletLoading.Support.Sampling.Profile.Stairs
