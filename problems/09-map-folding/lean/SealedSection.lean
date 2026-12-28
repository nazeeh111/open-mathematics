import FlatClip

/-! Restricting to an interval closed under every through relation preserves activity. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

/-- A block is closed under taking straight steps through a pair of arms. -/
def Sealed (r : Road) (i j : Nat) :=
  ∀ k, i ≤ k → k ≤ j → r.straight k →
    ∀ t, t < r.len → r.transit k t → i ≤ t ∧ t ≤ j

theorem Sealed.early (d : r.Sealed i j) (l : i≤k) (u : k≤j) (h : j<r.len)
    (p : r.straight k) (b : n≤i) : total (r.signal k) n = 0 := by
  apply no_contribution
  intro t m y
  have := (d k l u p t (by omega) y).1
  omega

theorem Sealed.late (d : r.Sealed i j) (l : i≤k) (u : k≤j)
    (p : r.straight k) (b : j<n) (v : n≤r.len) :
    total (r.signal k) n = total (r.signal k) r.len := by
  suffices ∀ t, n≤t → t≤r.len → total (r.signal k) n = total (r.signal k) t from
    this _ v (Nat.le_refl _)
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro m w
    by_cases e : n=t+1
    · rw [e]
    have z : ¬r.transit k t := by
      intro y
      have := (d k l u p t w y).2
      omega
    rw [total_step,signal_off z,Int.add_zero]
    exact ih (by omega) (by omega)

theorem Sealed.start (d : r.Sealed i j) (a : r.Active) (b : i≤j) (t : j<r.len)
    (x : r.straight i) : r.level i = r.base i := by
  rw [(a _ (by omega) x).1,d.early (Nat.le_refl i) b t x (Nat.le_refl i)]
  simp

theorem Sealed.section_active (d : r.Sealed i j) (a : r.Active) (b : i≤j) (t : j<r.len)
    (x : r.straight i) : (r.sectionAt i (j+1)).Active := by
  intro k u p
  change k < j+1-i at u
  have f : r.straight (i+k) := p
  have q := a _ (by omega : i+k<r.len) f
  have l := d.early (by omega) (by omega) t f (Nat.le_refl i)
  have e := r.total_rest i k k
  have z := r.total_rest i k (j+1-i)
  rw [l,Int.zero_add] at e z
  rw [Nat.add_sub_of_le (by omega : i≤j+1),
    d.late (by omega) (by omega) f (Nat.lt_succ_self j) t] at z
  have y : (r.sectionAt i (j+1)).level k = r.level (i+k) := by
    rw [rest_level,d.start a b t x,sectionAt,level,front_letters]
    rfl
  rw [y]
  rw [e,z] at q
  exact q

theorem Sealed.finish (d : r.Sealed i j) (a : r.Active) (b : i≤j) (t : j<r.len)
    (y : r.straight j) (s : r.dir j=false) : r.level j = 1 := by
  have v := d.late b (Nat.le_refl _) y (Nat.lt_succ_self j) t
  rw [total_step,signal_off (no_self _ _),Int.add_zero] at v
  rw [(a _ t y).1,v,(a _ t y).2]
  simp [s,base]

theorem Clip.last_index (d : r.Clip i j) : takeIndex i j (r.clipped i j).len = r.len := by
  have := d.last
  simp only [takeIndex,clipped];split <;> omega

theorem Clip.level_grade (d : r.Clip i j)
    (v : turn (r.letters i (j-i))=riseOf (r.read i j)) :
    (r.clipped i j).grade = r.grade := by
  have t := d.dist
  have q : (r.clipped i j).base 0=r.base 0 := by
    change r.base (takeIndex i j 0)=_
    rw [show takeIndex i j 0=0 from if_pos (Nat.zero_le _)]
  have z : (r.clipped i j).base (r.clipped i j).len=r.base r.len :=
    congrArg r.base d.last_index
  simp only [grade,z,q,clip_word,section_word (show i≤j by omega) d.last,turn_app,v,
    turn_cons,show turn []=0 from rfl,Int.add_zero]

end Morgan.Bank.Road
