import ActiveClip

/-! A core has straight end steps and no internal zero cut. The
inductive obligation may additionally exclude all-ground lists and isolated transits. -/
namespace Morgan.Bank.Road
open DiskWords Sweep

variable {r : Road} {i j k : Nat}

structure Core (r : Road) : Prop where
  good : r.Good
  active : r.Active
  first : r.straight 0
  ends : 0<r.len ∧ r.straight (r.len-1)
  long : 1<r.len
  joined : ∀ k, 0<k → k<r.len → r.straight k → ¬r.ClearCut k

def CoreRule := ∀ r : Road, r.Core → (∃ i, i<r.len ∧ r.straight i ∧ r.level i ≠ 1) →
  (∀ i j, ¬r.Only i j) → ActiveBefore r.len → r.Paper

theorem final_cut (h : ¬r.straight (r.len-1)) (l : 0<r.len) (g : r.Good) :
    r.ClearCut (r.len-1) := by
  have u : r.len-1 < r.len := by omega
  constructor
  · intro i v p
    have d : ¬r.transit i (r.len-1) := fun q =>
      h (g.child (by omega) u p q.2)
    conv => rhs; arg 2; rw [show r.len=r.len-1+1 by omega]
    rw [total_step,signal_off d,Int.add_zero]
  intro i b t
  rw [show i=r.len-1 by omega]
  exact fun q => (h q).elim

theorem drop_last (h : ¬r.straight (r.len-1)) (l : 0<r.len)
    (s : ActiveBefore r.len) (g : r.Good) (a : r.Active) : r.Paper := by
  let i := r.len-1
  have u : i < r.len := by unfold i;omega
  have b := s _ u (g.front (Nat.le_of_lt u))
    ((final_cut h l g).front (Nat.le_of_lt u) a)
  obtain ⟨x,e,w⟩ := b
  refine ⟨x,e,?_⟩
  have z : r.word=(r.front i).word++[r.read i (i+1)] := by
    have t := r.letters_split 0 i 1
    rw [show i+1=r.len by unfold i; omega] at t
    rw [word,t,Nat.zero_add,letters,letters,word,front_letters];rfl
  rw [z,marks_app,marks,if_neg (mt (is_pulse r i).mp h),marks,List.append_nil]
  exact w

theorem drop_first (h : ¬r.straight 0) (l : 0<r.len)
    (p : r.straight (r.len-1)) (s : ActiveBefore r.len)
    (g : r.Good) (a : r.Active) : r.Paper := by
  obtain ⟨k,u,d,v⟩ : ∃ k, 0<k ∧ k<r.len ∧ r.straight k ∧
      ∀ j, j<k → ¬r.straight j := by
    suffices ∀ i, i<r.len → r.straight i →
        ∃ k, 0<k ∧ k<r.len ∧ r.straight k ∧ ∀ j, j<k → ¬r.straight j from
      this _ (by omega) p
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro m t
      by_cases f : ∃ j, j<i ∧ r.straight j
      · obtain ⟨j,y,z⟩ := f
        exact ih _ y (by omega) z
      have w : i≠0 := by intro e;subst i;contradiction
      exact ⟨i,by omega,m,t,fun j x y => f ⟨j,x,y⟩⟩
  obtain ⟨b,f⟩ := v
  have cut : r.ClearCut k := by
    constructor
    · exact fun j y z => (f _ y z).elim
    exact fun _ _ m t => no_contribution
      (fun i l w => f _ l (g.child m (by omega) t w.2))
  have n := Nat.le_of_lt d
  exact cut.assemble d b a (s _ d (g.front n) (cut.front n a))
    (s _ (show r.len-k<r.len by omega) (g.rest n) (cut.rest n a (cut.at_base d b a)))

theorem active_of_core (w : CoreRule) (g : r.Good) (a : r.Active) : r.Paper := by
  generalize eq : r.len=n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have s : ActiveBefore r.len := fun d v f y => ih d.len (by omega) f y rfl
    by_cases q : ∃ i, i<r.len ∧ r.straight i ∧ r.level i≠1
    · have l : 0<r.len := by obtain ⟨i,x,_⟩ := q; omega
      by_cases y : r.straight (r.len-1)
      · by_cases t : r.straight 0
        · apply Classical.byContradiction
          intro f
          apply f
          have b : 1<r.len := by
            obtain ⟨i,d,p,n⟩ := q
            apply Classical.byContradiction
            intro z
            exact n (a.no_descendants d p
              (fun k u h => no_self r i ((show k=i by omega) ▸ h))).2
          refine w r ⟨g,a,t,⟨l,y⟩,b,?_⟩ q ?_ s
          · intro k e d p z
            have u := Nat.le_of_lt d
            exact f (z.assemble d p a (s _ d (g.front u) (z.front u a))
              (s _ (show r.len-k<r.len by omega) (g.rest u) (z.rest u a (z.at_base d p a))))
          intro i j b
          have v : i≠j := by intro h;subst j;exact no_self _ _ b.goes
          rcases Nat.lt_or_gt_of_ne v with z|z
          · exact f (Twin.used (.inl b) z g a s)
          exact f (Twin.used (.inr b) z g a s)
        exact drop_first t l y s g a
      exact drop_last y l s g a
    exact ground_paper (fun i l p => Classical.byContradiction (fun z => q ⟨i,l,p,z⟩))

theorem peak_of_core (w : CoreRule) : PeakPaths := by
  intro r g v _ p h _
  exact (active_of_core w g (g.active v h)).endOk
    (reaches_grade.mpr (by simp [h,base,p])) p

end Morgan.Bank.Road
