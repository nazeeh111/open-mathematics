import TwoRows

/-!
# Two certificates from the paper

Between two rays one cannot turn in and immediately back out.
This follows on the two pages separately and does not assume
normalization. Inserting a north ray between the turns can change
the verdict. The positive certificate is a three-piece derivation.
-/

namespace Ribbon
theorem noEW {w : Order} {i n : Nat} (h : Legal n w) (l : i+4≤n)
    (a : ray w i) (b : encl w (i+1) (i+2)) (c : encl w (i+3) (i+2))
    (d : ray w (i+3)) : False := by
  have x := (forward (show i<n by omega)).rev
  have y := forward (show i+2<n by omega)
  rw [show (i+2)%2=i%2 by omega] at y
  have k : encl w (i+1) (i+3) := by
    apply Classical.byContradiction
    intro z
    have f := h.mate_ray x y (sep.rev a) b z
    exact sep.exc a (f.trans c) b
  have u := forward (show i+3<n by omega)
  have v := (forward (show i+1<n by omega)).rev
  rw [show (i+3)%2=(i+1)%2 by omega] at u
  have f := h.mate_ray u v d c k.asymm
  exact sep.exc d c (f.trans b)
end Ribbon

namespace TwoRows.Examples
open ThreeRows.Rectangles ThreeRows.Bounded.Bits Morgan Morgan.Packed

def news : Word := #[true,false,false,false,false,true,false,false,false,false,false,false,true]
def nenws : Word := #[true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true]

/-- These local comparisons force N, E, W, S. -/
theorem news_impossible : ¬atHeight 2 news := by
  intro f
  obtain ⟨_,_,w,h⟩ := (at_two news).mp f
  let v := Ribbon.fromRanks w
  have g : Ribbon.Legal 4 v := Ribbon.unpack h rfl rfl
  have s0 : v 0 false < v 0 true :=
    h.rises _ _ _ (.down (r:=0) (c:=0) (by decide) (by decide))
  have s1 : v 1 true < v 1 false :=
    h.rises _ _ _ (.down (r:=0) (c:=1) (by decide) (by decide))
  have s2 : v 2 true < v 2 false :=
    h.rises _ _ _ (.down (r:=0) (c:=2) (by decide) (by decide))
  have s3 : v 3 true < v 3 false :=
    h.rises _ _ _ (.down (r:=0) (c:=3) (by decide) (by decide))
  have s4 : v 4 false < v 4 true :=
    h.rises _ _ _ (.down (r:=0) (c:=4) (by decide) (by decide))
  have t0 : v 1 false < v 0 false :=
    h.rises _ _ _ (.across (r:=0) (c:=0) (by decide) (by decide))
  have t1 : v 2 false < v 1 false :=
    h.rises _ _ _ (.across (r:=0) (c:=1) (by decide) (by decide))
  have t2 : v 2 false < v 3 false :=
    h.rises _ _ _ (.across (r:=0) (c:=2) (by decide) (by decide))
  have b1 : v 1 true < v 2 true :=
    h.rises _ _ _ (.across (r:=1) (c:=1) (by decide) (by decide))
  have b2 : v 3 true < v 2 true :=
    h.rises _ _ _ (.across (r:=1) (c:=2) (by decide) (by decide))
  have b3 : v 4 true < v 3 true :=
    h.rises _ _ _ (.across (r:=1) (c:=3) (by decide) (by decide))
  apply Ribbon.noEW g (i:=0) (by decide)
  · right
    change Ribbon.below v 1 0
    unfold Ribbon.below Ribbon.high Ribbon.low
    omega
  · change Ribbon.encl v 1 2
    unfold Ribbon.encl Ribbon.high Ribbon.low
    omega
  · change Ribbon.encl v 3 2
    unfold Ribbon.encl Ribbon.high Ribbon.low
    omega
  right
  change Ribbon.below v 4 3
  unfold Ribbon.below Ribbon.high Ribbon.low
  omega

/-- N(R reverse(CNCNRN))S is the upper word and S the other word. -/
theorem nenws_parse : intervalTest nenws := by
  have ok : Chart.localTest nenws=true := by decide
  obtain ⟨p,q,r⟩ := (Chart.local_iff nenws).mp ok
  have inner : DiskWords.Plain [0,2,0] := .pass .leaf (by decide) (by decide)
  have z : DiskWords.Plain [2,0,2,0,3,0] :=
    .skip (.lower .leaf inner (by decide)) (by decide)
  have u : DiskWords.Parts false ([0]++(3::[2,0,2,0,3,0].reverse)++[1]) := by
    rw [List.append_assoc]
    exact .cons (.mark (by decide)) (.cons (.aboveLeft z)
      (.cons (.mark (b:=1) (by decide)) .nil))
  have a : DiskWords.Parts true [1] := .cons (.mark (b:=1) (by decide)) .nil
  exact ⟨p,q,r,8,by decide,by decide,by decide,_,_,by decide,u,a⟩

theorem deleting_ray :
    atHeight 2 nenws ∧ ¬atHeight 2 news ∧
    Chart.accepts nenws=true ∧ Chart.accepts news=false := by
  have y := (interval_correct nenws).mp nenws_parse
  refine ⟨y,news_impossible,(Chart.accepts_iff _).mpr y,?_⟩
  cases e : Chart.accepts news with
  | false => rfl
  | true => exact False.elim (news_impossible ((Chart.accepts_iff _).mp e))

#print axioms Ribbon.noEW
#print axioms deleting_ray
end TwoRows.Examples
