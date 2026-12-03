import Lean

/-! Finite local profile lemma for three insertion sites. Each flank records the
two old colors absent on its far triple. The old colors are numbered 0 through 4.
The sixth color is implicit. -/
namespace NearInsertion

abbrev Color := Nat

structure Flank where
  retained : Color
  first : Color
  second : Color
  deriving DecidableEq, Repr

structure Site where
  left : Flank
  right : Flank
  deriving DecidableEq, Repr

def Flank.valid (f : Flank) : Bool :=
  f.retained < 5 && f.first < 5 && f.second < 5 &&
  f.retained != f.first && f.retained != f.second && f.first != f.second

def Site.valid (s : Site) : Bool :=
  s.left.valid && s.right.valid && s.left.retained != s.right.retained

abbrev Pick := Color × Color

def Site.options (s : Site) : List Pick :=
  [(s.left.retained,s.left.first), (s.left.retained,s.left.second),
   (s.right.retained,s.right.first), (s.right.retained,s.right.second)]

def compatible (u v : Pick) : Bool :=
  u.2 != v.2 && !(u.1 == v.2 && v.1 == u.2)

def threeOld (x y z : Site) : Bool :=
  x.options.any fun u => y.options.any fun v =>
    compatible u v && z.options.any fun w => compatible u w && compatible v w

def Site.free (s : Site) (c : Color) : Bool :=
  c != s.left.retained && c != s.right.retained

def Flank.offFar (f : Flank) (c : Color) : Bool :=
  c == f.first || c == f.second

def colors : List Color := [0,1,2,3,4]

/-- Leave x untouched, transfer at y. The two spokes avoid both flank pairs,
and the color at x is missing from both of its far triples. -/
def twoOld (x y : Site) : Bool :=
  colors.any fun c => x.left.offFar c && x.right.offFar c && y.free c &&
    colors.any fun d => c != d && x.free d && y.free d

def works (x y z : Site) : Bool :=
  threeOld x y z || twoOld x y || twoOld y x || twoOld x z ||
  twoOld z x || twoOld y z || twoOld z y

/-- Sorted complement pairs at all possible flanks and sorted distinct flank colors at a site. -/
def flanks : List Flank := colors.flatMap fun t => colors.flatMap fun a =>
  (colors.filter fun b => t != a && t != b && a < b).map fun b => ⟨t,a,b⟩

def sites : List Site := flanks.flatMap fun f =>
  (flanks.filter fun g => f.retained < g.retained).map fun g => ⟨f,g⟩

theorem colors_mem {c : Color} : c ∈ colors ↔ c < 5 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _+5 => simp [colors]

theorem flanks_mem (f : Flank) : f ∈ flanks ↔
    f.valid ∧ f.first < f.second := by
  rcases f with ⟨t,a,b⟩
  simp [flanks, List.mem_flatMap, List.mem_map, colors_mem, Flank.valid]
  grind

theorem sites_mem (s : Site) : s ∈ sites ↔
    s.valid ∧ s.left.retained < s.right.retained ∧
      s.left.first < s.left.second ∧ s.right.first < s.right.second := by
  rcases s with ⟨f,g⟩
  simp [sites, List.mem_flatMap, List.mem_map, flanks_mem, Site.valid]
  grind

/-- Lexicographically least profile in each color-permutation orbit. -/
def representatives : List Site :=
  [⟨⟨0,1,2⟩,⟨1,0,2⟩⟩, ⟨⟨0,1,2⟩,⟨1,0,3⟩⟩, ⟨⟨0,1,2⟩,⟨1,2,3⟩⟩,
   ⟨⟨0,1,2⟩,⟨1,3,4⟩⟩, ⟨⟨0,1,2⟩,⟨3,1,2⟩⟩, ⟨⟨0,1,2⟩,⟨3,1,4⟩⟩]

def thirdWorks (x y : Site) (w : Pick) : Bool :=
  x.options.any fun u => compatible u w && y.options.any fun v =>
    compatible u v && compatible v w

def missed (x y : Site) (f : Flank) : Bool :=
  !thirdWorks x y (f.retained,f.first) && !thirdWorks x y (f.retained,f.second)

def fallback (x y z : Site) : Bool :=
  twoOld x y || twoOld y x || twoOld x z ||
  twoOld z x || twoOld y z || twoOld z y

def row (x y : Site) : Bool :=
  let bad := flanks.filter (missed x y)
  bad.all fun f => bad.all fun g =>
    !(f.retained < g.retained) || fallback x y ⟨f,g⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem table_checked : representatives.all (fun x => sites.all (row x)) = true := by
  decide +kernel

private theorem realize_third {x y z : Site} {w : Pick}
    (hw : w ∈ z.options) (h : thirdWorks x y w) : threeOld x y z := by
  simp only [thirdWorks, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨u,hu,uw,v,hv,uv,vw⟩ := h
  simp only [threeOld, List.any_eq_true, Bool.and_eq_true]
  exact ⟨u,hu,v,hv,uv,w,hw,uw,vw⟩

private theorem missed_of_failure {x y z : Site} (f : Flank)
    (hf : f = z.left ∨ f = z.right) (h : threeOld x y z = false) :
    missed x y f := by
  have absent (c : Color) (hc : c = f.first ∨ c = f.second) :
      ¬thirdWorks x y (f.retained,c) := by
    intro hg
    have hm : (f.retained,c) ∈ z.options := by
      rcases hf with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [Site.options]
    have impossible := realize_third hm hg
    simp [h] at impossible
  simpa [missed] using And.intro (absent _ (Or.inl rfl)) (absent _ (Or.inr rfl))

/-- Exact finite alternative for one normalized first site and two arbitrary sorted sites. -/
theorem normalized_alternative {x y z : Site} (hx : x ∈ representatives)
    (hy : y ∈ sites) (hz : z ∈ sites) : works x y z := by
  have hr := (List.all_eq_true.mp ((List.all_eq_true.mp table_checked) x hx)) y hy
  by_cases h : threeOld x y z = true
  · simp [works,h]
  have hf := Bool.eq_false_iff.mpr h
  simp only [sites, List.mem_flatMap, List.mem_map, List.mem_filter] at hz
  obtain ⟨f,hfmem,g,⟨hgmem,hl⟩,rfl⟩ := hz
  have lf := missed_of_failure f (Or.inl rfl) hf
  have rg := missed_of_failure g (Or.inr rfl) hf
  simp only [row, List.all_eq_true, List.mem_filter] at hr
  have b := hr f ⟨hfmem,lf⟩ g ⟨hgmem,rg⟩
  simpa [works,hf,hl,fallback] using b

def sortedRename (perm : List Nat) (s : Site) : Site := Id.run do
  let nf (f : Flank) : Flank :=
    let a := perm.getD f.first 5
    let b := perm.getD f.second 5
    ⟨perm.getD f.retained 5,min a b,max a b⟩
  let l := nf s.left
  let r := nf s.right
  return if l.retained < r.retained then ⟨l,r⟩ else ⟨r,l⟩

/-- Try sending the retained color of either flank to 0 and the two colors
absent on its far triple to 1 and 2. The other two colors can be exchanged. -/
def relabelings (s : Site) : List (List Color) :=
  [s.left,s.right].flatMap fun f =>
    let rest := colors.filter fun c => c != f.retained && c != f.first && c != f.second
    [[f.first,f.second], [f.second,f.first]].flatMap fun pq =>
      [rest,rest.reverse].map fun uv =>
        let order := f.retained :: (pq ++ uv)
        colors.map fun c => order.idxOf c

/-- Every sorted site admits one of the six representatives by a permutation. -/
theorem orbit_coverage {s : Site} (hs : s ∈ sites) :
    ∃ p : List Color, p.Perm colors ∧ sortedRename p s ∈ representatives := by
  have h : sites.all (fun t => (relabelings t).any fun p =>
      decide (p.Perm colors) && representatives.contains (sortedRename p t)) = true := by
    decide +kernel
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp ((List.all_eq_true.mp h) s hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hp
  exact ⟨p,hp⟩

private theorem renamed_mem {p : List Color} (hp : p.Perm colors)
    {s : Site} (hs : s ∈ sites) : sortedRename p s ∈ sites := by
  have len : p.length = 5 := hp.length_eq
  have bounds {i : Color} (hi : i < 5) : p.getD i 5 < 5 := by
    have h : i < p.length := len ▸ hi
    apply colors_mem.mp
    apply hp.mem_iff.mp
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have reflects {i j : Color} (hi : i < 5) (hj : j < 5) :
      p.getD i 5 = p.getD j 5 ↔ i = j :=
    List.getD_inj (len ▸ hi) (len ▸ hj) (hp.symm.nodup (by decide))
  let m := fun i => p.getD i 5
  let nf := fun f : Flank => Flank.mk (m f.retained)
    (min (m f.first) (m f.second)) (max (m f.first) (m f.second))
  have member (f : Flank) (hf : f.valid) : (nf f) ∈ flanks := by
    simp only [Flank.valid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hf
    rcases hf with ⟨⟨⟨⟨⟨ht,ha⟩,hb⟩,hta⟩,htb⟩,hab⟩
    have hta' : m f.retained ≠ m f.first := fun h => hta ((reflects ht ha).mp h)
    have htb' : m f.retained ≠ m f.second := fun h => htb ((reflects ht hb).mp h)
    have hab' : m f.first ≠ m f.second := fun h => hab ((reflects ha hb).mp h)
    have ht' : m f.retained < 5 := bounds ht
    have ha' : m f.first < 5 := bounds ha
    have hb' : m f.second < 5 := bounds hb
    rw [flanks_mem]
    rcases Nat.lt_or_gt_of_ne hab' with h | h
    · simp [nf, Flank.valid, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h),
        ht', ha', hb', hta', htb', hab', h]
    · simp [nf, Flank.valid, Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h),
        ht', ha', hb', hta', htb', Ne.symm hab', h]
  obtain ⟨hsvalid, _, _, _⟩ := (sites_mem s).mp hs
  obtain ⟨⟨hL,hR⟩,hLR⟩ := (show (s.left.valid ∧ s.right.valid) ∧ s.left.retained ≠ s.right.retained by
    simpa only [Site.valid, Bool.and_eq_true, bne_iff_ne] using hsvalid)
  have old {f : Flank} (h : f.valid) : f.retained < 5 := by
    simp only [Flank.valid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    exact h.1.1.1.1.1
  have distinct : m s.left.retained ≠ m s.right.retained :=
    fun h => hLR ((reflects (old hL) (old hR)).mp h)
  change (if m s.left.retained < m s.right.retained then
    ⟨nf s.left,nf s.right⟩ else ⟨nf s.right,nf s.left⟩) ∈ sites
  simp only [sites, List.mem_flatMap, List.mem_map, List.mem_filter]
  split
  · rename_i h
    exact ⟨_,member _ hL,_,⟨member _ hR, decide_eq_true h⟩,rfl⟩
  · rename_i h
    have gt : m s.right.retained < m s.left.retained := Nat.lt_of_le_of_ne
      (Nat.le_of_not_lt h) distinct.symm
    exact ⟨_,member _ hR,_,⟨member _ hL, decide_eq_true gt⟩,rfl⟩

/-- A common relabeling permits one of the two repairs for three arbitrary sorted profiles. -/
theorem arbitrary_profiles {x y z : Site} (hx : x ∈ sites)
    (hy : y ∈ sites) (hz : z ∈ sites) :
    ∃ p : List Color, p.Perm colors ∧
      works (sortedRename p x) (sortedRename p y) (sortedRename p z) := by
  obtain ⟨p,hp,hx'⟩ := orbit_coverage hx
  exact ⟨p,hp,normalized_alternative hx' (renamed_mem hp hy) (renamed_mem hp hz)⟩

#print axioms arbitrary_profiles
#print axioms normalized_alternative
#print axioms orbit_coverage

end NearInsertion
