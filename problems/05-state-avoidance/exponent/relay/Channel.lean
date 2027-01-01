import Lower

/- A designated copy of a ramp table, possibly sending its guard
   elsewhere at either endpoint of the active range. -/
namespace IntervalAvoidance
open StateAvoidance
namespace Layout

variable (t : Layout)

def need (u z d : Nat) :=
  (t.active u ∧ u < t.B ∧ t.B+t.p < u+t.m ∧ t.Arc z d 0) ∨
  ∃ y, ∀ h < d, ∃ x, t.read (u+(y+h)%t.m) = some x ∧ t.Arc z d x

private theorem cross (l c r : Nat) (hit : c ≤ t.lift (l+r)) :
    ∃ j ≤ r, c ≤ t.lift (l+j) ∧ (j = 0 ∨ t.lift (l+(j-1)) < c) := by
  induction r with
  | zero => exact ⟨0,Nat.le_refl _,hit,Or.inl rfl⟩
  | succ r ih =>
    by_cases h : c ≤ t.lift (l+r)
    · obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j,by omega,h⟩
    exact ⟨r+1,Nat.le_refl _,hit,Or.inr (by simpa using Nat.lt_of_not_ge h)⟩

theorem patched_near {u : Nat} (a : t.B < u+t.m) (b : u < t.B+t.p)
    (z d : Nat) (dp : d ≤ t.p) : t.need u z d := by
  let l := min u t.B
  have lo : t.B-t.m ≤ l := by unfold l; omega
  have hi : l ≤ t.B := Nat.min_le_right _ _
  have lu : l ≤ u := Nat.min_le_left _ _
  have sz := t.size
  obtain ⟨c,hc,hc',matchc⟩ := align sz.1 (t.lift l) z
  have reach := t.long_enough lo hi
  obtain ⟨j,hj,atj,bef⟩ := t.cross l c (t.m-2*t.p-1) (by omega)
  obtain ⟨_,arc⟩ := t.traverse hc atj bef dp
  have mass := t.mass
  by_cases rightSide : t.B ≤ l+j
  · right
    have offset : u ≤ l+j+t.p := by omega
    refine ⟨l+j+t.p-u,fun h hh => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : l+j+t.p-u+h < t.m),
      show u+(l+j+t.p-u+h)=l+j+h+t.p by omega,t.read_right (by omega) (by omega),
      Nat.add_sub_cancel]
    exact ⟨_,rfl,t.arc_lift matchc (arc h hh).1 (arc h hh).2⟩
  have ul : u=l := by unfold l at *; omega
  by_cases leftSide : l+j+d ≤ t.B
  · right
    refine ⟨j,fun h hh => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : j+h < t.m),ul,← Nat.add_assoc,t.read_left (by omega)]
    exact ⟨_,rfl,t.arc_lift matchc (arc h hh).1 (arc h hh).2⟩
  left
  refine ⟨by unfold active; omega,by omega,by omega,?_⟩
  obtain ⟨lw,up⟩ := arc (t.B-(l+j)) (by omega)
  rw [Nat.add_sub_of_le (by omega : l+j ≤ t.B)] at lw up
  have z0 := t.arc_lift matchc lw up
  rw [t.lift_B,Nat.mul_mod_left] at z0
  exact z0

theorem patched {u : Nat} (hu : u < t.D) (z d : Nat) (dp : d ≤ t.p) :
    t.need u z d := by
  by_cases a : t.B < u+t.m ∧ u < t.B+t.p
  · exact t.patched_near a.1 a.2 z d dp
  rcases t.interval hu z d dp with ⟨e,_⟩|h
  · have := t.pos
    unfold active at e
    omega
  · exact Or.inr h
end Layout

structure Channel {S : Type} (δ : S → Fin 2 → S) (t : Layout)
    (q : S) (G O : Nat → S) : Prop where
  hold : ∀ u, run δ q (clock u) = q
  advance : ∀ u, run δ q (block u) = G 0
  move : ∀ u, run δ (G 0) (clock u) = G (u%t.D)
  returnQ : ∀ u, ¬ t.active (u%t.D) → run δ (G 0) (block u) = q
  inside : ∀ u, t.active (u%t.D) → u%t.D < t.B → t.B+t.p < u%t.D+t.m →
       run δ (G 0) (block u) = O 0
  pushO : ∀ u i, i < t.m → run δ (O i) (block u) =
       match t.read (u%t.D+i) with
       | none => q
       | some x => O x
  separate : ∀ i j, i < t.m → j < t.m → O i = O j → i = j

namespace Channel
variable {S : Type} (δ : S → Fin 2 → S) (t : Layout)
    (q : S) (G O : Nat → S) (U : S → Prop)

def reached (w : Word) (x : S) := ∃ y, U y ∧ run δ y w = x

structure Full (w : Word) (d : Nat) : Prop where
  q0 : reached δ U w q
  g0 : reached δ U w (G 0)
  dense : ∀ z, ∃ i ≤ d, reached δ U w (O ((z+i)%t.m))

variable {δ t q G O U}
variable (H : Channel δ t q G O)
variable {w : Word} {d : Nat}

theorem next {x : S} (hit : reached δ U w x) (v : Word) :
    reached δ U (w++v) (run δ x v) := by
  obtain ⟨y,hy,h⟩ := hit
  exact ⟨y,hy,by rw [← h]; exact List.foldl_append⟩

include H in
theorem retain (ok : Full δ t q G O U w d) (lt : d < t.p) (u : Nat) :
    reached δ U (w++block u) q ∧ reached δ U (w++block u) (G 0) := by
  constructor
  · by_cases e : t.active (u%t.D)
    · obtain ⟨lo,hi⟩ := e
      obtain ⟨j,hj,found⟩ := ok.dense (t.B-u%t.D)
      have h := next found (block u)
      have first : t.B-u%t.D+j<t.m := by omega
      rw [H.pushO _ _ (Nat.mod_lt _ t.size.1),Nat.mod_eq_of_lt first,
        show u%t.D+(t.B-u%t.D+j)=t.B+j by omega,t.read_gap (by omega) (by omega)] at h
      exact h
    · have h := next ok.g0 (block u)
      rwa [H.returnQ _ e] at h
  · have h := next ok.q0 (block u)
    rwa [H.advance] at h

include H in
theorem cheap (ok : Full δ t q G O U w d) (lt : d < t.p)
    (u : Nat) (hu : u%t.D < t.fee) : Full δ t q G O U (w++block u) d := by
  obtain ⟨a,b⟩ := H.retain ok lt u
  refine ⟨a,b,fun z => ?_⟩
  let x := u%t.D
  let y := z+2*t.m-x
  have xr : x < 2*t.m := by unfold x; unfold Layout.fee at hu; omega
  have add : x+y=z+2*t.m := by unfold y; omega
  obtain ⟨j,hj,got⟩ := ok.dense y
  have h := next got (block u)
  have e : (x+(y+j)%t.m)%t.m=(z+j)%t.m := by
    rw [Nat.add_mod_mod,← Nat.add_assoc,add,show z+2*t.m+j=z+j+2*t.m by omega,
      Nat.add_mul_mod_self_right]
  rw [H.pushO _ _ (Nat.mod_lt _ t.size.1),t.quiet hu (Nat.mod_lt _ t.size.1),e] at h
  exact ⟨j,hj,h⟩

include H in
theorem charge (ok : Full δ t q G O U w d) (lt : d < t.p)
    (u : Nat) : Full δ t q G O U (w++block u) (d+1) := by
  obtain ⟨a,b⟩ := H.retain ok lt u
  refine ⟨a,b,fun z => ?_⟩
  have pd : 0 < t.D := by have := t.size; omega
  rcases t.patched (Nat.mod_lt u pd) z (d+1) (by omega) with h|⟨y,plan⟩
  · obtain ⟨ac,l,r,⟨j,hj,eq⟩⟩ := h
    have g := next ok.g0 (block u)
    rw [H.inside _ ac l r,eq] at g
    exact ⟨j,hj,g⟩
  obtain ⟨i,hi,hit⟩ := ok.dense y
  obtain ⟨x,readout,⟨j,hj,eq⟩⟩ := plan i (by omega)
  have g := next hit (block u)
  rw [H.pushO _ _ (Nat.mod_lt _ t.size.1),readout] at g
  subst x
  exact ⟨j,hj,g⟩

private theorem snoc {P : Word → Prop} (base : P [])
    (extend : ∀ w l, P w → P (w++[l])) (w : Word) : P w := by
  have every (v : Word) : P v.reverse := by
    induction v with
    | nil => exact base
    | cons a v ih => rw [List.reverse_cons]; exact extend v.reverse a ih
  simpa using every w.reverse

include H in
theorem parse (initial : Full δ t q G O U [] d)
    (v : Word) (short : d*t.fee + v.length < t.p*t.fee) :
    ∃ (w : Word) (u j : Nat), v=w++clock u ∧ j*t.fee+u ≤ d*t.fee + v.length ∧
      Full δ t q G O U w j := by
  revert short
  apply snoc (P:=fun v => d*t.fee + v.length < t.p*t.fee →
    ∃ (w : Word) (u j : Nat), v=w++clock u ∧ j*t.fee+u ≤ d*t.fee + v.length ∧
      Full δ t q G O U w j)
  · intro _
    exact ⟨[],0,d,rfl,by simp,initial⟩
  intro s l ih len
  have add : (s++[l]).length=s.length+1 := by simp
  obtain ⟨w,u,j,eq,budget,ok⟩ := ih (by omega)
  have lt : j<t.p := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_right t.fee e
    omega
  by_cases h : l=b
  · subst l
    refine ⟨w,u+1,j,?_,by omega,ok⟩
    rw [eq,show clock (u+1)=clock u++[b] from List.replicate_succ',List.append_assoc]
  have hl : l=a := by
    have e : l=a ∨ l=b := by
      have every : ∀ x : Fin 2, x=a ∨ x=b := by decide
      exact every l
    exact e.resolve_right h
  have e : s++[l]=(w++block u)++clock 0 := by
    rw [eq,hl,List.append_assoc]
    simp only [block,clock,List.replicate_zero,List.append_nil]
  by_cases h : u%t.D<t.fee
  · exact ⟨w++block u,0,j,e,by omega,H.cheap ok lt u h⟩
  have low := Nat.mod_le u t.D
  refine ⟨w++block u,0,j+1,e,?_,H.charge ok lt u⟩
  rw [Nat.succ_mul]
  omega

include H in
theorem core (initial : Full δ t q G O U [] d)
    (v : Word) (short : d*t.fee + v.length < t.p*t.fee) :
    reached δ U v q ∧ ∃ i < t.D, reached δ U v (G i) := by
  obtain ⟨w,u,j,rfl,_,ok⟩ := H.parse initial v short
  have a := next ok.q0 (clock u)
  rw [H.hold] at a
  have b := next ok.g0 (clock u)
  rw [H.move] at b
  exact ⟨a,_,Nat.mod_lt _ (by have := t.size; omega),b⟩

end Channel
end IntervalAvoidance
#print axioms IntervalAvoidance.Channel.core
