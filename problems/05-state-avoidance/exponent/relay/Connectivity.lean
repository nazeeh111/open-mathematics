import Mixed

namespace IntervalAvoidance.Relay
open StateAvoidance

variable {S : Type} (δ : S → Fin 2 → S) (x : S)

theorem app (u v : Word) : run δ x (u++v) = run δ (run δ x u) v :=
  List.foldl_append

variable {δ} {t : Layout} {ι : t.St → S} {cut : Nat} {dst : S}
def localSet (t : Layout) (ι : t.St → S) (x : S) :=
  ∃ y, last t y ∧ x=ι y

def centre (t : Layout) (ι : t.St → S) (x : S) :=
  x=ι (t.C 0) ∨ x=ι (t.G 0)

def Closed (δ : S → Fin 2 → S) (Z : S → Prop) (u : Word) :=
  ∀ y, Z y → Z (run δ y u)

theorem combine {Z : S → Prop} {u v : Word} (l : Closed δ Z u) (r : Closed δ Z v) :
    Closed δ Z (u++v) := by
  intro y hy
  rw [app]
  exact r _ (l _ hy)

namespace Patch
variable (P : Patch t δ ι cut dst)
include P

theorem interior : run δ (ι (t.G 0)) (block (t.B-1)) = ι (t.O 0) := by
  have := t.size
  have := t.mass
  have := t.hp
  apply P.channel.inside
  all_goals rw [Nat.mod_eq_of_lt (by omega : t.B-1<t.D)]
  · unfold Layout.active; omega
  · omega
  · omega

theorem cross : run δ (ι (t.C 0)) ([a]++block cut) = dst := by
  have c : run δ (ι (t.C 0)) [a] = ι (t.G 0) := P.channel.advance 0
  rw [app,c,P.guard,Nat.mod_eq_of_lt P.valid.2.1,if_pos rfl]

theorem from_root (v : t.St) : ∃ w, run δ (ι (t.C 0)) w = ι v := by
  rcases t.cases_st v with ⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩
  · have := P.chain
    rw [show i=0 by omega]; exact ⟨[],rfl⟩
  · refine ⟨block 0 ++ clock i,?_⟩
    rw [app,P.channel.advance,P.channel.move,Nat.mod_eq_of_lt h]
  · refine ⟨block 0 ++ block (t.B-1) ++ clock i,?_⟩
    rw [app,app,P.channel.advance,P.interior,P.rotate,t.outer_clock t.period,
      Nat.zero_add,Nat.mod_eq_of_lt h]

theorem remains (u : Nat) (ok : u%t.D ≠ cut) :
    Closed δ (localSet t ι) (block u) := by
  rintro _ ⟨y,h,rfl⟩
  rcases h with rfl|rfl|⟨i,hi,rfl⟩
  · exact ⟨_,Or.inr (Or.inl rfl),P.channel.advance u⟩
  · rw [P.guard,if_neg ok]
    split
    · exact ⟨_,Or.inr (Or.inr ⟨0,t.size.1,rfl⟩),rfl⟩
    exact ⟨_,Or.inl rfl,rfl⟩
  · rw [P.apply_gate,t.outer_clock (by have := t.size; omega),if_neg
      (diff t (Nat.mod_lt _ t.period) P.valid.2.1),t.gate]
    exact ⟨_,out t P.chain _,rfl⟩

theorem central (u : Nat) (off : ¬ t.active (u%t.D)) :
    Closed δ (centre t ι) (block u) := by
  rintro _ (rfl|rfl)
  · exact Or.inr (P.channel.advance u)
  · exact Or.inl (P.channel.returnQ u off)

theorem cheap {u : Nat} (h : u<t.m) :
    Closed δ (centre t ι) (block u) ∧ Closed δ (localSet t ι) (block u) := by
  have hl : u%t.D < t.m := Nat.lt_of_le_of_lt (Nat.mod_le ..) h
  have no := t.short_off hl
  exact ⟨P.central _ no,P.remains _ (fun e => no (e.symm ▸ P.valid.2.2))⟩

theorem endstep : Closed δ (centre t ι) (block (t.B+1)) ∧
    Closed δ (localSet t ι) (block (t.B+1)) ∧
    run δ (ι (t.O 0)) (block (t.B+1)) = ι (t.C 0) ∧
    run δ (ι (t.G 0)) (block (t.B+1)) = ι (t.C 0) := by
  have := t.size
  have := t.hp
  have e := Nat.mod_eq_of_lt (by omega : t.B+1<t.D)
  have no : ¬ t.active ((t.B+1)%t.D) := by rw [e]; unfold Layout.active; omega
  refine ⟨P.central _ no,P.remains _ (fun h => no (h.symm ▸ P.valid.2.2)),
    ?_,P.channel.returnQ _ no⟩
  rw [P.channel.pushO _ _ t.size.1,e,Nat.add_zero,t.read_gap (by omega) (by omega)]

theorem clean (Z : S → Prop) (stable : ∀ u ≤ t.B+1, Closed δ Z (block u)) :
    ∃ w, Closed δ Z w ∧ ∀ y, localSet t ι y → run δ y w = ι (t.C 0) := by
  have sz := t.size
  have one (x : S) (hx : localSet t ι x) :
      ∃ u, Closed δ Z u ∧ Closed δ (centre t ι) u ∧ Closed δ (localSet t ι) u ∧
            centre t ι (run δ x u) := by
    obtain ⟨y,h,rfl⟩ := hx
    rcases h with rfl|rfl|⟨i,hi,rfl⟩
    · exact ⟨[],fun _ a => a,fun _ a => a,fun _ a => a,Or.inl rfl⟩
    · exact ⟨[],fun _ a => a,fun _ a => a,fun _ a => a,Or.inr rfl⟩
    let j := (t.m-i)%t.m
    have hj := Nat.mod_lt (t.m-i) sz.1
    have z : (j+i)%t.m=0 := by
      unfold j
      rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega : i ≤ t.m),Nat.mod_self]
    obtain ⟨u,l⟩ := P.cheap hj
    obtain ⟨v,r,c,_⟩ := P.endstep
    refine ⟨block j ++ block (t.B+1),combine (stable _ (by unfold j; omega))
      (stable _ (Nat.le_refl _)),combine u v,combine l r,Or.inl ?_⟩
    have bound : j<t.D := by unfold j; omega
    rw [app,P.channel.pushO _ _ hi,Nat.mod_eq_of_lt bound,t.early hj hi,z]
    exact c
  have all (xs : List t.St) :
      ∃ w, Closed δ Z w ∧ Closed δ (localSet t ι) w ∧
        ∀ y ∈ xs, last t y → centre t ι (run δ (ι y) w) := by
    induction xs with
    | nil => exact ⟨[],fun _ a => a,fun _ a => a,by simp⟩
    | cons x xs ih =>
      obtain ⟨u,hz,ho,done⟩ := ih
      by_cases ha : last t x
      · obtain ⟨v,hv,hc,hl,cap⟩ := one _ (ho _ ⟨x,ha,rfl⟩)
        refine ⟨u++v,combine hz hv,combine ho hl,?_⟩
        intro y hy k
        rw [app]
        rcases List.mem_cons.mp hy with rfl|e
        · exact cap
        exact hc _ (done _ e k)
      refine ⟨u,hz,ho,?_⟩
      intro y hy k
      rcases List.mem_cons.mp hy with rfl|e
      · exact False.elim (ha k)
      exact done _ e k
  obtain ⟨w,h,_,hw⟩ := all (List.finRange t.n)
  refine ⟨w++block (t.B-1)++block (t.B+1),
    combine (combine h (stable _ (by omega))) (stable _ (Nat.le_refl _)),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have mem : x ∈ List.finRange t.n :=
    List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩
  rw [app,app]
  rcases hw _ mem hx with a|a
  · rw [a,P.channel.advance]; exact P.endstep.2.2.2
  · rw [a,P.interior]; exact P.endstep.2.2.1

end Patch

variable (t s : Layout)

theorem reset (ht : t.L=1) (hs : s.L=1) (gap : s.B+1 < low t) :
    ∃ w, ∀ x, run (step t s) x w = Sum.inr (t.C 0) := by
  let Z : Pair s t → Prop := localSet t Sum.inr
  have P := patch0 t s hs
  have J := patch1 t s ht
  have stab (u : Nat) (hu : u ≤ s.B+1) : Closed (step t s) Z (block u) :=
    J.remains _ (by have := Nat.mod_le u t.D; omega)
  obtain ⟨v,_,hv⟩ := J.clean (fun _ => True) (fun _ _ _ _ => trivial)
  obtain ⟨w,hw,clear⟩ := P.clean Z stab
  have crossClosed := combine (stab 0 (by omega)) (stab s.B (by omega))
  refine ⟨[a]++w++([a]++block s.B)++v,?_⟩
  intro x
  rw [app,app,app (step t s) x [a] w]
  apply hv
  have mem : R t s (run (step t s) x [a]) := ⟨x,rfl⟩
  rcases split_image t s ht hs mem with l|r
  · rw [clear _ l,P.cross]
    exact ⟨_,Or.inl rfl,rfl⟩
  exact crossClosed _ (hw _ r)

theorem connected (ht : t.L=1) (hs : s.L=1) (gap : s.B+1 < low t) :
    StronglyConnected (step t s) := by
  obtain ⟨w,hw⟩ := reset t s ht hs gap
  intro x y
  cases y with
  | inl y =>
    obtain ⟨z,hz⟩ := (patch0 t s hs).from_root y
    refine ⟨w++([a]++block (low t))++z,?_⟩
    rw [app,app,hw,(patch1 t s ht).cross,hz]
  | inr y =>
    obtain ⟨z,hz⟩ := (patch1 t s ht).from_root y
    exact ⟨w++z,by rw [app,hw,hz]⟩

theorem sync (ht : t.L=1) (hs : s.L=1) (gap : s.B+1 < low t) :
    Synchronizing (step t s) := by
  obtain ⟨w,hw⟩ := reset t s ht hs gap
  exact ⟨w,_,hw⟩

end IntervalAvoidance.Relay

#print axioms IntervalAvoidance.Relay.connected
#print axioms IntervalAvoidance.Relay.sync
