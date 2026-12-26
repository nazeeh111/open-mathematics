import Std

/-! Two noncrossing matchings on the same finite line cannot have
opposite unit rises in one height function. No drawing theorem is used. -/
namespace Morgan.Arches

abbrev Line := Nat → Prop
abbrev Chords := Nat → Nat → Prop

def inside (u v x : Nat) : Prop := u < x ∧ x < v ∨ v < x ∧ x < u

def Apart (u v x y : Nat) : Prop := inside u v x ↔ inside u v y

theorem swap {u v x y : Nat} (h : Apart u v x y) (ux : u ≠ x) (uy : u ≠ y)
    (vx : v ≠ x) (vy : v ≠ y) : Apart x y u v := by
  unfold Apart inside at *
  omega

structure Matching (P : Line) (m : Chords) : Prop where
  live : ∀ {i j}, m i j → P i
  total : ∀ {i}, P i → ∃ j, m i j
  symm : ∀ {i j}, m i j → m j i
  diff : ∀ {i j}, m i j → i ≠ j
  unique : ∀ {i j k}, m i j → m i k → j = k
  laminar : ∀ {i j k l}, m i j → m k l → Apart i j k l

def Slope (m : Chords) (h : Nat → Int) (d : Int) :=
  ∀ {i j}, m i j → i < j → h j = h i + d

variable {P : Line} {m r : Chords} {a b c d : Nat}

theorem innermost (t : Matching P m) (p : ∃ i, P i) :
    ∃ a b, m a b ∧ a < b ∧ ∀ x, P x → ¬ inside a b x := by
  suffices ∀ n i j, m i j → i < j → j - i = n →
      ∃ a b, m a b ∧ a < b ∧ ∀ x, P x → ¬ inside a b x by
    obtain ⟨i,hi⟩ := p
    obtain ⟨j,hij⟩ := t.total hi
    rcases Nat.lt_or_gt_of_ne (t.diff hij) with ij | ji
    · exact this _ _ _ hij ij rfl
    · exact this _ _ _ (t.symm hij) ji rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j ij lt en
    by_cases hh : ∃ x, P x ∧ inside i j x
    · obtain ⟨x,hx,hix⟩ := hh
      obtain ⟨y,xy⟩ := t.total hx
      have hiy := (t.laminar ij xy).mp hix
      unfold inside at hix hiy
      rcases Nat.lt_or_gt_of_ne (t.diff xy) with a | b
      · exact ih (y-x) (by omega) _ _ xy a rfl
      · exact ih (x-y) (by omega) _ _ (t.symm xy) b rfl
    · exact ⟨i,j,ij,lt,fun x hx k => hh ⟨x,hx,k⟩⟩

def rest (P : Line) (a b : Nat) : Line := fun x => P x ∧ x ≠ a ∧ x ≠ b

def trim (P : Line) (m : Chords) (a b : Nat) : Chords :=
  fun i j => rest P a b i ∧ rest P a b j ∧ m i j

theorem trimmed (t : Matching P m) (e : m a b) :
    Matching (rest P a b) (trim P m a b) := by
  refine ⟨fun h => h.1,?_,fun h => ⟨h.2.1,h.1,t.symm h.2.2⟩,
    fun h => t.diff h.2.2, fun h k => t.unique h.2.2 k.2.2,
    fun h k => t.laminar h.2.2 k.2.2⟩
  intro i hi
  obtain ⟨j,ij⟩ := t.total hi.1
  refine ⟨j,hi,⟨t.live (t.symm ij),?_,?_⟩,ij⟩
  · rintro rfl
    exact hi.2.2 (t.unique (t.symm ij) e)
  · rintro rfl
    exact hi.2.1 (t.unique (t.symm ij) (t.symm e))

def splice (P : Line) (r : Chords) (a b c d : Nat) : Chords :=
  fun i j => trim P r a b i j ∨ i = c ∧ j = d ∨ i = d ∧ j = c

theorem outside {u v : Nat} (lt : a < b) (gap : ∀ x, P x → ¬ inside a b x)
    (hu : rest P a b u) (hv : rest P a b v) : Apart u v a b := by
  have gu := gap u hu.1
  have gv := gap v hv.1
  unfold rest at hu hv
  unfold Apart inside at *
  omega

theorem spliced (t : Matching P r) (lt : a < b) (gap : ∀ x, P x → ¬ inside a b x)
    (ac : r a c) (bd : r b d) (hc : rest P a b c) (hd : rest P a b d) (cd : c ≠ d) :
    Matching (rest P a b) (splice P r a b c d) := by
  have neither {i j} (ij : trim P r a b i j) : i ≠ c ∧ i ≠ d := by
    constructor
    · rintro rfl
      exact ij.2.1.2.1 (t.unique ij.2.2 (t.symm ac))
    · rintro rfl
      exact ij.2.1.2.2 (t.unique ij.2.2 (t.symm bd))
  have keep {i j} (ij : trim P r a b i j) : Apart i j c d :=
    (t.laminar ij.2.2 ac).symm.trans ((outside lt gap ij.1 ij.2.1).trans (t.laminar ij.2.2 bd))
  have kin {i j} (ij : trim P r a b i j) : Apart c d i j := by
    have q : trim P r a b j i := ⟨ij.2.1,ij.1,t.symm ij.2.2⟩
    exact swap (keep ij) (neither ij).1 (neither ij).2 (neither q).1 (neither q).2
  constructor
  · rintro i j (ij|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    exact ij.1
    exact hc
    exact hd
  · intro i hi
    obtain ⟨j,ij⟩ := t.total hi.1
    by_cases ja : j = a
    · subst j
      exact ⟨d,.inr (.inl ⟨t.unique (t.symm ij) ac,rfl⟩)⟩
    by_cases jb : j = b
    · subst j
      exact ⟨c,.inr (.inr ⟨t.unique (t.symm ij) bd,rfl⟩)⟩
    exact ⟨j,.inl ⟨hi,⟨t.live (t.symm ij),ja,jb⟩,ij⟩⟩
  · rintro i j (ij|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    exact .inl ⟨ij.2.1,ij.1,t.symm ij.2.2⟩
    exact .inr (.inr ⟨rfl,rfl⟩)
    exact .inr (.inl ⟨rfl,rfl⟩)
  · rintro i j (ij|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    exact t.diff ij.2.2
    exact cd
    exact cd.symm
  · intro i j k hij hik
    rcases hij with ij|ij
    · rcases hik with ik|ik
      · exact t.unique ij.2.2 ik.2.2
      have := neither ij
      omega
    rcases hik with ik|ik
    · have := neither ik
      omega
    omega
  · rintro i j k l (ij|⟨rfl,rfl⟩|⟨rfl,rfl⟩) (kl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact t.laminar ij.2.2 kl.2.2
    · exact keep ij
    · exact (keep ij).symm
    · exact kin kl
    · unfold Apart inside; omega
    · unfold Apart inside; omega
    · have := kin kl
      unfold Apart inside at *
      omega
    · unfold Apart inside; omega
    · unfold Apart inside; omega

private theorem lower_step {h : Nat → Int} (t : Matching P r)
    (down : Slope r h (-1)) (ac : r a c) (bd : r b d)
    (up : h b = h a + 1) (lt : a < b) (gap : ∀ x, P x → ¬ inside a b x)
    (hc : rest P a b c) (hd : rest P a b d) (cd : c ≠ d) :
    (c < d → h d = h c + -1) ∧ (d < c → h c = h d + -1) := by
  have n := t.laminar ac bd
  have u := gap c hc.1
  have v := gap d hd.1
  have m := down ac
  have o := down bd
  have m' := down (t.symm ac)
  have o' := down (t.symm bd)
  unfold rest at hc hd
  unfold Apart inside at n u v
  omega

theorem incompatible {P : Line} {m r : Chords} (support : List Nat) (cov : ∀ i, P i → i ∈ support)
    (live : ∃ i, P i) (top : Matching P m) (bot : Matching P r)
    {h : Nat → Int} (up : Slope m h 1) (down : Slope r h (-1)) : False := by
  obtain ⟨a,b,ab,lt,gap⟩ := innermost top live
  obtain ⟨c,ac⟩ := bot.total (top.live ab)
  obtain ⟨d,bd⟩ := bot.total (top.live (top.symm ab))
  have ua := up ab lt
  have cb : c ≠ b := by
    rintro rfl
    have := down ac lt
    omega
  have da : d ≠ a := by
    rintro rfl
    have := down (bot.symm bd) lt
    omega
  have cd : c ≠ d := by
    rintro rfl
    exact top.diff ab (bot.unique (bot.symm ac) (bot.symm bd))
  have hc : rest P a b c := ⟨bot.live (bot.symm ac),(bot.diff ac).symm,cb⟩
  have hd : rest P a b d := ⟨bot.live (bot.symm bd),da,(bot.diff bd).symm⟩
  have ll := lower_step bot down ac bd ua lt gap hc hd cd
  have low : Slope (splice P r a b c d) h (-1) := by
    rintro i j (ij|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact down ij.2.2
    · exact ll.1
    · exact ll.2
  exact incompatible (P := rest P a b) (m := trim P m a b) (r := splice P r a b c d) (h := h) (support.erase a)
    (fun i hi => (List.mem_erase_of_ne hi.2.1).mpr (cov i hi.1))
    ⟨c,hc⟩ (trimmed top ab) (spliced bot lt gap ac bd hc hd cd)
    (fun ij => up ij.2.2) low
termination_by support.length
decreasing_by
  have mem := cov a (top.live ab)
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

#print axioms incompatible
end Morgan.Arches
