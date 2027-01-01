import MarkedFill

/-! A complete executable proof with explicit finite completion.
The geometric part is also stated for any tiler verified on the
opened remainders. Existence here makes no complexity claim about
the finite completion routine. -/
namespace PalletLoading.Marked.Serial
open Lines

variable {a b W H n K A B u v : ℕ} {T : Fin n → Box}
  {sel : ℕ → Bool} {coords : History} {P : Waste.Board}

/-- A cell outside the remaining set can move horizontally to a
completely free route out of the board. -/
def Opened (W H : ℕ) (s : Cells) : Prop :=
  s ⊆ (board W H).cells ∧
  ∀ x y, x < W → y < H → (x,y) ∉ s →
    ∃ t < W, (∀ j, min x t ≤ j → j ≤ max x t → (j,y) ∉ s) ∧
      ∀ j < H, (t,j) ∉ s

theorem opened_free (pa : 0 < a) (pb : 0 < b) (g : Good T W H a b) :
    let mark := marksFor T a b W H
    let z := points T a b W H mark
    let obs := readings T a b W H mark
    Opened W H (free a b W H z obs) := by
  let mark := marksFor T a b W H
  let z := points T a b W H mark
  have eq : touched z = mark := rfl
  have fr := free_iff pa pb g eq (point_iff pa pb g mark)
  refine ⟨fun x hx => ((fr x).mp hx).1,?_⟩
  intro x y hx hy absent
  have inside : (x,y) ∈ (board W H).cells := by
    simp [Box.cells,Box.xs,Box.ys,board,axis_mem,hx,hy]
  have gone : Removed T W H mark (x,y) := by
    by_contra no
    exact absent ((fr _).mpr ⟨inside,no⟩)
  obtain ⟨-,t,ht,_,horizontal,vertical⟩ := to_boundary pa pb g x y gone
  refine ⟨t,ht,?_,?_⟩
  · exact fun j lo hi mem => ((fr _).mp mem).2 (horizontal j lo hi)
  · exact fun j hj mem => ((fr _).mp mem).2 (vertical j hj)

theorem leftover (pa : 0 < a) (pb : 0 < b) (g : Good T W H a b)
    (same : touched coords = sel) (actual : ∀ p, p ∈ coords ↔ p ∈ missing T W H) :
    Solvable a b (free a b W H coords (readings T a b W H sel)) := by
  classical
  let I := Finset.univ.filter (fun i => ¬ Saved T sel i)
  refine ⟨n,T,I,fun i _ => g.dir i,fun i _ j _ ne => g.sep i j ne,?_⟩
  intro p
  rw [free_iff pa pb g same actual]
  constructor
  · rintro ⟨inside,left⟩
    obtain ⟨i,unsaved,member⟩ := (residual g inside).mp left
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,unsaved⟩,member⟩
  · rintro ⟨i,mem,member⟩
    have inside := g.sub (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,member⟩)
    exact ⟨inside,(residual g inside).mpr ⟨i,(Finset.mem_filter.mp mem).2,member⟩⟩

private theorem put_back {l rest : List Box} {s : Cells}
    (valid : ∀ p ∈ l, Shape a b p ∧ p.cells ⊆ s)
    (apart : l.Pairwise (fun p q => Disjoint p.cells q.cells))
    (tiling : Tiling a b (release l s) rest) : Tiling a b s (l++rest) := by
  induction l generalizing s with
  | nil => exact tiling
  | cons p l ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨sep,others⟩ := List.pairwise_cons.mp apart
    apply Tiling.put head.1 head.2
    apply ih _ others tiling
    intro q hq
    obtain ⟨shape,fit⟩ := tail q hq
    exact ⟨shape,fun z hz => Finset.mem_sdiff.mpr
      ⟨fit hz,Finset.disjoint_left.mp (sep q hq).symm hz⟩⟩

theorem combine_completion (pa : 0 < a) (pb : 0 < b) (g : Good T W H a b)
    (same : touched coords = sel) (actual : ∀ p, p ∈ coords ↔ p ∈ missing T W H)
    {rest : List Box}
    (tiling : Tiling a b (free a b W H coords (readings T a b W H sel)) rest) :
    checkOutput W H a b n (fixed a b W coords (readings T a b W H sel) ++ rest) = true := by
  let l := fixed a b W coords (readings T a b W H sel)
  have inside (p : Box) (hp : p ∈ l) : ∃ i, T i = p := by
    obtain ⟨i,-,eq⟩ := (fixed_iff pa pb g sel p coords same).mp hp
    exact ⟨i,eq⟩
  have legal : ∀ p ∈ l, Shape a b p ∧ p.cells ⊆ cover T := by
    intro p hp
    obtain ⟨i,rfl⟩ := inside p hp
    exact ⟨g.dir i,fun z hz => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩⟩
  have apart : l.Pairwise (fun p q => Disjoint p.cells q.cells) := by
    apply List.Pairwise.imp_of_mem _ (show l.Nodup from no_repeat _ _ _ _ _)
    intro p q h₁ h₂ ne
    obtain ⟨i,rfl⟩ := inside p h₁
    obtain ⟨j,rfl⟩ := inside q h₂
    exact g.sep i j (fun eq => ne (congrArg T eq))
  unfold free at tiling
  rw [body_eq g actual] at tiling
  have all := put_back legal apart tiling
  apply all.output pa pb _ g.sub
  unfold cover
  rw [Finset.card_biUnion (by intro i _ j _ h; exact g.sep i j h)]
  have eq (i : Fin n) : (T i).cells.card = a*b := by
    rw [Box.size]
    rcases g.dir i with ⟨x,y⟩|⟨x,y⟩ <;> simp [x,y,Nat.mul_comm]
  simp [eq]

abbrev Solver := ℕ → ℕ → Cells → Option (List Box)

def Works (f : Solver) : Prop :=
  ∀ a b W H s, 0 < a → a ≤ b → a.Coprime b → Opened W H s → Solvable a b s →
    ∃ l, f a b s = some l ∧ Tiling a b s l

def useSolver (f : Solver) : Filler := fun P z obs =>
  let hold := fixed P.a P.b P.W z obs
  let s := free P.a P.b P.W P.H z obs
  (f P.a P.b s).map (hold ++ ·)

theorem finite_works : Works solve := fun _ _ _ _ _ _ _ _ _ good => solve_spec good

theorem filled (pa : 0 < a) (ab : a ≤ b) (cop : a.Coprime b) (g : Good T W H a b)
    {f : Solver} (works : Works f) :
    let sel := marksFor T a b W H
    let z := points T a b W H sel
    let obs := readings T a b W H sel
    ∃ out, useSolver f ⟨W,H,a,b,n⟩ z obs = some out ∧ checkOutput W H a b n out = true := by
  let sel := marksFor T a b W H
  let z := points T a b W H sel
  let obs := readings T a b W H sel
  have pb := pa.trans_le ab
  have same : touched z = sel := rfl
  have actual := point_iff pa pb g sel
  obtain ⟨rest,eq,tiling⟩ := works a b W H (free a b W H z obs) pa ab cop
    (opened_free pa pb g) (leftover pa pb g same actual)
  refine ⟨fixed a b W z obs ++ rest,?_,combine_completion pa pb g same actual tiling⟩
  change (f a b (free a b W H z obs)).map (fixed a b W z obs ++ ·) = _
  rw [eq]
  rfl

def allowance (A B u v n : ℕ) :=
  match Waste.kernel A B u v n with
  | .search P => sweepCap P (Waste.parameter A B u v n)
  | _ => 0

/-- Any solver that succeeds on tileable opened regions suffices.
Untrusted words cannot invalidate the physical post-check.
The next theorem instantiates this with the actual finite search. -/
theorem with_solver {f : Solver} (works : Works f) (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    RealPacks A B u v n ↔ ∃ code : Data,
      code.length ≤ allowance A B u v n ∧ check A B u v n code (useSolver f) = true := by
  constructor
  · intro packable
    obtain ⟨valid,equiv⟩ := Waste.correct (A:=A) (B:=B) hu hv hn
    cases e : Waste.kernel A B u v n with
    | yes => exact ⟨[],Nat.zero_le _,by simp [check,e]⟩
    | no =>
      rw [e] at equiv
      exact False.elim (equiv.mp packable)
    | search P =>
      rw [e] at valid
      have pa := valid.1.2.2.1
      have ab := valid.1.2.2.2.1
      have cop := valid.1.2.2.2.2.1
      obtain ⟨T,g,code,_,hi,readCode,_⟩ := every_search hu hv hn e packable
      obtain ⟨out,proposed,accepted⟩ := filled pa ab cop g works
      have fill : useSolver f P (points T P.a P.b P.W P.H (marksFor T P.a P.b P.W P.H))
          (readings T P.a P.b P.W P.H (marksFor T P.a P.b P.W P.H)) = some out :=
        proposed
      refine ⟨code,by simpa [allowance,e] using hi,?_⟩
      rw [check,e]
      unfold readings at fill
      simp only [readCode,fill,accepted]
  · exact fun ⟨_,_,ok⟩ => check_sound hu hv hn ok

def accept (A B u v n : ℕ) (code : Data) : Bool :=
  check A B u v n code (useSolver solve)

/-- Full five-integer equivalence with automatic marked columns.
The finite solver can take exponential time. -/
theorem bit_iff (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    RealPacks A B u v n ↔ ∃ code : Data,
      code.length ≤ allowance A B u v n ∧ accept A B u v n code = true :=
  with_solver finite_works hu hv hn

theorem bit_sound {code : Data} (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (ok : accept A B u v n code = true) :
    RealPacks A B u v n := check_sound hu hv hn ok

theorem bit_short (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (branch : Waste.kernel A B u v n = .search P)
    (small : P.H < 3*(P.a*P.b)) :
    RealPacks A B u v n ↔ ∃ code : Data,
      code.length ≤ 618*(Waste.parameter A B u v n)^2 ∧
      accept A B u v n code = true := by
  simpa [allowance,branch,sweepCap,small] using (bit_iff (A:=A) (B:=B) hu hv hn)

theorem bit_bound (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    RealPacks A B u v n ↔ ∃ code : Data,
      code.length ≤ 28230*(Waste.parameter A B u v n)^3 ∧
      accept A B u v n code = true := by
  constructor
  · intro yes
    obtain ⟨code,len,ok⟩ := (bit_iff hu hv hn).mp yes
    refine ⟨code,len.trans ?_,ok⟩
    unfold allowance
    split
    · unfold sweepCap
      split
      · have pos : 0 < Waste.parameter A B u v n :=
          lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
      · exact le_rfl
    · exact Nat.zero_le _
  · exact fun ⟨_,_,ok⟩ => bit_sound hu hv hn ok

#print axioms fixed_iff
#print axioms free_iff
#print axioms opened_free
#print axioms search_sound
#print axioms search_complete
#print axioms finite_works
#print axioms leftover
#print axioms combine_completion
#print axioms with_solver
#print axioms bit_sound
#print axioms bit_iff
#print axioms bit_short
#print axioms bit_bound

end PalletLoading.Marked.Serial
