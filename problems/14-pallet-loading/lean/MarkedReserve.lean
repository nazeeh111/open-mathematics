import MarkedAll

/-! Each stored observation has an implicit column index. Recover the
physical grids at those indices and identify repeated reports. -/
namespace PalletLoading.Marked.Serial
open List Lines

variable {a b W H n t : ℕ} {T : Fin n → Box} {p : Box}

def readings (T : Fin n → Box) (a b W H : ℕ) (sel : ℕ → Bool) :=
  ((columns T a b W H sel).filter Row.marked).map Row.profile

def atLine (a b t : ℕ) (s : Profile) : List Box :=
  let z := recoverOrigins a b t ⟨0,s,true⟩
  z.1.map (fun v => ⟨v.1,v.2,b,a⟩) ++ z.2.map (fun v => ⟨v.1,v.2,a,b⟩)

def assemble (a b : ℕ) : List ℕ → List Profile → List Box
  | t::ts, s::ss => atLine a b t s ++ assemble a b ts ss
  | _,_ => []

theorem aligned_readings (T : Fin n → Box) (a b W H : ℕ) (sel : ℕ → Bool) :
    readings T a b W H sel =
      ((range W).filter sel).map (fun t => (column T a b H sel t).profile) := by
  unfold readings columns
  generalize range W = ts
  induction ts with
  | nil => rfl
  | cons j ts ih =>
    rw [map_cons,filter_cons,filter_cons,
      show (column T a b H sel j).marked = sel j from rfl]
    cases e : sel j <;> simp [ih]

theorem assemble_mem (a b : ℕ) (ts : List ℕ) (f : ℕ → Profile) (p : Box) :
    p ∈ assemble a b ts (ts.map f) ↔ ∃ t ∈ ts, p ∈ atLine a b t (f t) := by
  induction ts with
  | nil => simp [assemble]
  | cons j ts ih => simp [assemble,ih]

private theorem indices (T : Fin n → Box) (b : ℕ) (flag : Bool) (v : ℕ × ℕ)
    (is : List (Fin n)) :
    v ∈ origins T b flag is ↔
      ∃ i ∈ is, decide ((T i).w = b) = flag ∧ ((T i).x,(T i).y) = v := by
  induction is with
  | nil => simp [origins]
  | cons i is ih =>
    rw [origins]
    by_cases eq : decide ((T i).w = b) = flag
    · rw [if_pos eq,mem_cons,ih]
      constructor
      · rintro (same|⟨j,hj,yes,val⟩)
        · exact ⟨i,by simp,eq,same.symm⟩
        · exact ⟨j,mem_cons_of_mem _ hj,yes,val⟩
      · rintro ⟨j,hj,yes,val⟩
        rcases mem_cons.mp hj with rfl|hj
        · exact Or.inl val.symm
        · exact Or.inr ⟨j,hj,yes,val⟩
    · rw [if_neg eq,ih]
      constructor
      · rintro ⟨j,hj,yes,val⟩
        exact ⟨j,mem_cons_of_mem _ hj,yes,val⟩
      · rintro ⟨j,hj,yes,val⟩
        rcases mem_cons.mp hj with rfl|hj
        · contradiction
        · exact ⟨j,hj,yes,val⟩

private theorem touches (T : Fin n → Box) (b t : ℕ) (flag : Bool) (v : ℕ × ℕ) :
    v ∈ origins T b flag (incident T t) ↔
      ∃ i, t ∈ (T i).xs ∧ decide ((T i).w = b) = flag ∧ ((T i).x,(T i).y) = v := by
  simp only [indices,incident_iff]

theorem column_reading (pa : 0 < a) (pb : 0 < b) (g : Good T W H a b)
    (sel : ℕ → Bool) (t : ℕ) (p : Box) :
    p ∈ atLine a b t (column T a b H sel t).profile ↔
      ∃ i, t ∈ (T i).xs ∧ T i = p := by
  have eq : recoverOrigins a b t ⟨0,(column T a b H sel t).profile,true⟩ =
      (origins T b true (incident T t), origins T b false (incident T t)) := by
    obtain ⟨ea,eb⟩ := per_orientation g (sorted T) t
    unfold incident
    rw [ea,eb]
    exact column_origins pa pb g sel t
  simp only [atLine,eq,mem_append,mem_map,touches]
  constructor
  · rintro (⟨v,⟨i,hi,wide,ev⟩,rfl⟩|⟨v,⟨i,hi,tall,ev⟩,rfl⟩)
    · have w := of_decide_eq_true wide
      have h : (T i).h = a := by have := kinds g i; omega
      refine ⟨i,hi,?_⟩
      rw [← ev,← w,← h]
    · have ne := of_decide_eq_false tall
      have info := (kinds g i).resolve_left (fun z => ne z.1)
      refine ⟨i,hi,?_⟩
      rw [← ev,← info.2.1,← info.2.2]
  · rintro ⟨i,hi,rfl⟩
    rcases kinds g i with ⟨w,h⟩|⟨ne,w,h⟩
    · refine Or.inl ⟨_,⟨i,hi,decide_eq_true w,rfl⟩,?_⟩
      rw [← w,← h]
    · refine Or.inr ⟨_,⟨i,hi,decide_eq_false ne,rfl⟩,?_⟩
      rw [← w,← h]

private def boxDec : DecidableEq Box := by
  intro p q
  cases p
  cases q
  simp only [Box.mk.injEq]
  infer_instance

local instance : DecidableEq Box := boxDec

def fixed (a b W : ℕ) (coords : History) (obs : List Profile) :=
  (assemble a b ((range W).filter (touched coords)) obs).dedup

theorem no_repeat (a b W : ℕ) (coords : History) (obs : List Profile) :
    (fixed a b W coords obs).Nodup := nodup_dedup _

theorem fixed_iff (pa : 0 < a) (pb : 0 < b) (g : Good T W H a b)
    (sel : ℕ → Bool) (p : Box) (coords : History) (same : touched coords = sel) :
    p ∈ fixed a b W coords (readings T a b W H sel) ↔
    ∃ i, Saved T sel i ∧ T i = p := by
  rw [fixed,mem_dedup,same,aligned_readings,assemble_mem]
  simp only [mem_filter,mem_range,column_reading pa pb g]
  constructor
  · rintro ⟨j,⟨_,mark⟩,i,hi,eq⟩
    exact ⟨i,⟨j,hi,mark⟩,eq⟩
  · rintro ⟨i,⟨j,hi,mark⟩,eq⟩
    have h := axis_mem.mp (g.xL i hi)
    exact ⟨j,⟨by omega,mark⟩,i,hi,eq⟩

abbrev Cells := Finset (ℕ × ℕ)

def wholeBoard (W H : ℕ) (coords : History) :=
  (board W H).cells \ coords.toFinset

def release : List Box → Cells → Cells
  | [],S => S
  | p::ps,S => release ps (S \ p.cells)

theorem release_iff (S : Cells) (L : List Box) (p : ℕ × ℕ) :
    p ∈ release L S ↔ p ∈ S ∧ ∀ q ∈ L, p ∉ q.cells := by
  induction L generalizing S with
  | nil => simp [release]
  | cons q qs ih =>
    rw [release,ih,Finset.mem_sdiff,forall_mem_cons,and_assoc]

def free (a b W H : ℕ) (coords : History) (obs : List Profile) :=
  release (fixed a b W coords obs) (wholeBoard W H coords)

variable {coords : History} {sel : ℕ → Bool}

theorem body_eq (g : Good T W H a b)
    (actual : ∀ p, p ∈ coords ↔ p ∈ missing T W H) :
    wholeBoard W H coords = cover T := by
  ext z
  rw [wholeBoard,Finset.mem_sdiff,mem_toFinset,actual,missing,Finset.mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun no => h.2 ⟨h.1,no⟩,fun h => ⟨g.sub h,fun x => x.2 h⟩⟩

theorem free_iff (pa : 0 < a) (pb : 0 < b) (g : Good T W H a b)
    (same : touched coords = sel) (actual : ∀ p, p ∈ coords ↔ p ∈ missing T W H)
    (p : ℕ × ℕ) :
    p ∈ free a b W H coords (readings T a b W H sel) ↔
      p ∈ (board W H).cells ∧ ¬Removed T W H sel p := by
  rw [free,release_iff,wholeBoard,Finset.mem_sdiff,mem_toFinset,actual]
  simp only [fixed_iff pa pb g sel _ coords same,Removed]
  constructor
  · rintro ⟨⟨inside,no⟩,clear⟩
    exact ⟨inside,fun h => h.elim no (fun ⟨i,taken,here⟩ =>
      clear (T i) ⟨i,taken,rfl⟩ here)⟩
  · rintro ⟨inside,no⟩
    refine ⟨⟨inside,fun gap => no (Or.inl gap)⟩,?_⟩
    rintro q ⟨i,taken,rfl⟩ here
    exact no (Or.inr ⟨i,taken,here⟩)

end PalletLoading.Marked.Serial
