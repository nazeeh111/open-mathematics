import VerticalSchedule

/-! Resource use on a vertical chain. Strict increase along the
interior gaps prevents disjoint occurrences of the same strand. -/
namespace Morgan.Sweep

inductive Path : Nat → List Gap → Nat → Prop where
  | nil (a) : Path a [] a
  | cons {g : Gap} {K b} (h : Path g.dn K b) (live : g.dn = 0 → K = []) :
      Path g.up (g :: K) b

variable {L K C D P R : List Gap} {a b c d : Nat} {g : Gap} {y : Nat → Nat}

theorem Path.head (h : Path a (g::L) b) :
    a = g.up ∧ Path g.dn L b ∧ (g.dn = 0 → L = []) := by cases h; exact ⟨rfl,by assumption,by assumption⟩

theorem Path.end_eq (h : Path a [] b) : a = b := by cases h; rfl

theorem Path.single (g : Gap) : Path g.up [g] g.dn :=
  .cons (.nil _) (fun _ => rfl)

theorem Path.startZero (h : Path a L 0) (p : a ≠ 0) : L ≠ [] := by
  rintro rfl
  exact p h.end_eq

theorem Path.glue (l : Path a L b) (r : Path b R c) (ne : b = 0 → R = []) :
    Path a (L++R) c := by
  induction l with
  | nil => exact r
  | @cons g K b h v ih =>
    apply Path.cons (ih r ne)
    intro x
    have t := v x
    subst K
    rw [List.nil_append]
    exact ne (h.end_eq.symm.trans x)

theorem Path.split (h : Path a (L++R) b) :
    ∃ k, Path a L k ∧ Path k R b ∧ (L ≠ [] → k = 0 → R = []) := by
  induction L generalizing a with
  | nil => exact ⟨a,.nil _,h,by simp⟩
  | cons x L ih =>
    rw [List.cons_append] at h
    obtain ⟨rfl,t,v⟩ := h.head
    obtain ⟨k,p,q,e⟩ := ih t
    refine ⟨k,.cons p (fun i => (List.append_eq_nil_iff.mp (v i)).1),q,?_⟩
    intro _ eq
    by_cases m : L = []
    · subst L
      exact (List.append_eq_nil_iff.mp (v (p.end_eq.trans eq))).2
    exact e m eq

theorem Path.unique (h : Path a L b) (u : Path c L d) (live : L ≠ []) : a = c ∧ b = d := by
  induction L generalizing a c with
  | nil => contradiction
  | cons x L ih =>
    refine ⟨h.head.1.trans u.head.1.symm,?_⟩
    by_cases e : L = []
    · subst L
      exact h.head.2.1.end_eq.symm.trans u.head.2.1.end_eq
    exact (ih h.head.2.1 u.head.2.1 e).2

def Rising (y : Nat → Nat) (L : List Gap) := ∀ v ∈ L, Ordered y v

theorem Path.higher (h : Path a L b) (strong : Rising y L) (mem : g ∈ L) :
    a = g.up ∨ (g.up ≠ 0 ∧ (a ≠ 0 → y a < y g.up)) := by
  induction h with
  | nil => contradiction
  | @cons x T b q z ih =>
    rcases List.mem_cons.mp mem with eq|m
    · subst g; exact .inl rfl
    have xt : x.dn ≠ 0 := fun e => by rw [z e] at m; contradiction
    have inner := ih (fun p v => strong p (List.mem_cons_of_mem _ v)) m
    have o := strong x List.mem_cons_self
    rcases inner with e|⟨ne,hi⟩
    · rw [← e]
      exact .inr ⟨xt,fun k => o k xt⟩
    · exact .inr ⟨ne,fun k => Nat.lt_trans (o k xt) (hi xt)⟩

theorem Path.functional (h : Path a L b) (strong : Rising y L) {x z : Gap}
    (hx : x ∈ L) (hz : z ∈ L) (same : x.up = z.up) : x = z := by
  induction h with
  | nil => contradiction
  | @cons g l b rest e ih =>
    have tt : Rising y l := fun p v => strong p (List.mem_cons_of_mem _ v)
    have noteq {k : Gap} (m : k ∈ l) : g.up ≠ k.up := by
      have v : g.dn ≠ 0 := fun n => by rw [e n] at m; contradiction
      have ord := strong _ List.mem_cons_self
      intro eq
      rcases rest.higher tt m with t|⟨ne,lt⟩
      · have po : g.up ≠ 0 := by omega
        have := ord po v
        rw [eq,← t] at this
        omega
      have n : g.up ≠ 0 := by omega
      have o := ord n v
      have p := lt v
      rw [eq] at o
      omega
    rcases List.mem_cons.mp hx with rfl|m <;> rcases List.mem_cons.mp hz with rfl|n
    · rfl
    · exact False.elim (noteq n same)
    · exact False.elim (noteq m same.symm)
    exact ih tt m n

theorem front (u : Path a L 0) (ne : L ≠ []) (v : Path a K b)
    (sub : K ⊆ C) (s : L ⊆ C)
    (f : ∀ x ∈ C, ∀ z ∈ C, x.up = z.up → x = z) : ∃ R, L = K ++ R := by
  induction K generalizing a L with
  | nil => exact ⟨L,rfl⟩
  | cons g K ih =>
    cases L with
    | nil => contradiction
    | cons t L =>
      have eq := f t (s List.mem_cons_self) g (sub List.mem_cons_self)
        (u.head.1.symm.trans v.head.1)
      subst t
      by_cases z : K = []
      · subst K; exact ⟨L,rfl⟩
      have live : g.dn ≠ 0 := fun e => z (v.head.2.2 e)
      obtain ⟨R,rfl⟩ := ih u.head.2.1 (u.head.2.1.startZero live) v.head.2.1
        (fun _ m => sub (List.mem_cons_of_mem _ m)) (fun _ m => s (List.mem_cons_of_mem _ m))
      exact ⟨R,rfl⟩

structure Part (a b : Nat) (L R : List Gap) : Prop where
  upper : Path 0 L a
  lower : Path b R 0
  high : a = 0 → L = []
  low : b = 0 → R = []

theorem window (u : Path 0 C 0) (strong : Rising y C)
    (v : Path a K b) (live : K ≠ []) (sub : K ⊆ C) :
    ∃ L R, Part a b L R ∧ C = L ++ (K ++ R) := by
  have func : ∀ x ∈ C, ∀ z ∈ C, x.up = z.up → x = z :=
    fun _ hx _ hz => u.functional strong hx hz
  cases K with
  | nil => contradiction
  | cons g K =>
    obtain ⟨L,D,hd⟩ := List.append_of_mem (sub (a := g) List.mem_cons_self)
    have hh := u
    rw [hd] at hh
    obtain ⟨k,p,q,r⟩ := hh.split
    have kq := q.head.1.trans v.head.1.symm
    subst k
    have s : (g::D) ⊆ C := by rw [hd]; exact fun _ m => List.mem_append.mpr (.inr m)
    obtain ⟨R,hr⟩ := front q (by simp) v sub s func
    rw [hr] at hd q
    obtain ⟨j,pl,pr,lw⟩ := q.split
    have eq := (pl.unique v live).2
    subst j
    refine ⟨L,R,⟨p,pr,?_,lw live⟩,hd⟩
    intro h
    apply Classical.byContradiction
    intro nl
    have := r nl h
    contradiction

theorem Part.path (w : Part a b L R) (m : Path a C b) : Path 0 (L++(C++R)) 0 := by
  have tail := m.glue w.lower w.low
  by_cases nz : a = 0
  · rw [w.high nz,List.nil_append]
    exact nz ▸ tail
  exact w.upper.glue tail (fun e => False.elim (nz e))

end Morgan.Sweep
