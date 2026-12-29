import EightGluing

/-!
# Nine points certify the bound for arbitrary interior-disjoint packings

A tetrahedron containing a marked triangle has one or two slots. Each
slot is assigned to a point strictly inside the tetrahedron, with no
repeated assignment inside one tetrahedron. The same point cannot serve
two cells with disjoint interiors. The verified assignments below use
just nine points. No hull coverage or face incidence sums enter this proof.
-/

namespace EightPoints.Packing
open ExteriorPath

/-- A tuple (x,y,z,d) represents (x/d,y/d,z/d) with d positive. -/
abbrev Sample := Int × Int × Int × Int
abbrev Weights := Int × Int × Int × Int

def mass (w : Weights) : Int := w.1 + w.2.1 + w.2.2.1 + w.2.2.2

def weighted (t : Tet) (w : Weights) (g : Point → Int) : Int :=
  w.1 * g (point t.1) + w.2.1 * g (point t.2.1) +
  w.2.2.1 * g (point t.2.2.1) + w.2.2.2 * g (point t.2.2.2)

/-- Exact equality of all three coordinates after clearing denominators.
Each coefficient divided by the sum of the four is strictly positive. -/
def Barycentric (q : Sample) (t : Tet) (w : Weights) : Prop :=
  0 < q.2.2.2 ∧ 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.1 ∧ 0 < w.2.2.2 ∧
    mass w * q.1 = q.2.2.2 * weighted t w (fun p => p.1) ∧
    mass w * q.2.1 = q.2.2.2 * weighted t w (fun p => p.2.1) ∧
    mass w * q.2.2.1 = q.2.2.2 * weighted t w (fun p => p.2.2)

def Interior (q : Sample) (t : Tet) : Prop :=
  ∃ w, Barycentric q t w

/-- No pair shares a rational point with strictly positive barycentric
coordinates in both cells. This condition follows from disjoint interiors. -/
def Disjoint (T : List Tet) :=
  T.Pairwise (fun s t => ∀ q : Sample, Interior q s → ¬ Interior q t)

abbrev Block := Sample × List (Tet × Weights)

/-- One point in each row, followed by the cells assigned to this point
and the corresponding positive barycentric weights in label order. -/
def probes : List Block :=
[
  ((11,7,-1,4),[
    ((0,1,2,3),(5,9,5,1)),((0,1,2,4),(10,4,1,5)),
    ((0,1,2,5),(35,38,22,5)),((0,1,2,6),(9,12,6,1)),
    ((0,1,2,7),(15,16,8,1))]),
  ((3,6,-1,3),[
    ((0,1,2,3),(5,1,4,5)),((0,2,3,4),(30,16,24,5)),
    ((0,2,3,5),(9,5,6,1)),((0,2,3,6),(25,7,8,5)),
    ((0,2,3,7),(15,6,8,1))]),
  ((13,3,1,5),[
    ((0,1,3,4),(1,7,7,5)),((0,1,3,5),(7,2,1,5)),
    ((0,1,3,6),(5,12,3,5)),((0,1,3,7),(3,4,2,1)),
    ((1,2,3,4),(10,1,9,5)),((1,2,3,5),(23,7,15,5)),
    ((1,2,3,6),(27,5,13,5))]),
  ((9,-1,5,3),[
    ((0,1,5,7),(5,16,30,9)),((1,2,4,5),(3,2,5,35)),
    ((1,2,5,7),(3,1,10,1)),((1,3,4,5),(3,2,15,55)),
    ((1,3,5,7),(6,1,5,3)),((1,5,6,7),(22,25,5,8))]),
  ((11,3,7,4),[
    ((0,1,4,7),(1,8,8,7)),((1,2,4,7),(8,1,5,6)),
    ((1,3,4,7),(13,1,15,11)),((1,4,5,7),(2,10,5,3)),
    ((1,4,6,7),(48,50,5,37))]),
  ((4,-1,8,3),[
    ((0,3,5,7),(1,4,10,9)),((1,3,5,7),(1,3,5,6)),
    ((2,3,5,7),(1,8,20,16)),((3,4,5,7),(26,5,55,49)),
    ((3,5,6,7),(2,15,5,8))]),
  ((-1,2,5,3),[
    ((0,3,6,7),(5,16,30,9)),((1,3,5,6),(2,8,5,45)),
    ((1,3,6,7),(1,3,10,1)),((2,3,5,6),(2,18,15,85)),
    ((2,3,6,7),(1,6,5,3)),((3,4,6,7),(22,5,40,8))]),
  ((-1,5,7,4),[
    ((0,2,6,7),(15,4,50,11)),((1,2,4,6),(2,3,15,80)),
    ((1,2,6,7),(2,2,15,1)),((2,3,4,6),(3,2,25,110)),
    ((2,3,6,7),(4,6,5,5)),((2,5,6,7),(14,15,70,1))]),
  ((4,3,4,2),[
    ((0,2,4,7),(5,2,50,23)),((1,2,4,7),(1,1,5,3)),
    ((2,3,4,7),(1,1,20,8)),((2,4,5,7),(1,7,1,3)),
    ((2,4,6,7),(1,55,5,19))])]

def assigned (b : Block) (t : Tet) : Bool := b.2.any fun p => p.1 == t

def charge (b : Block) (t : Tet) : Int := if assigned b t then 1 else 0

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem nine : probes.length = 9 := by decide

theorem weights_ok : ∀ b ∈ probes, ∀ e ∈ b.2, Barycentric b.1 e.1 e.2 := by
  unfold Barycentric
  decide

theorem charges_ok : cells.all (fun t =>
    slots t == total (fun b => charge b t) probes) = true := by decide

theorem charged_inside {b : Block} (hb : b ∈ probes) {t : Tet}
    (h : assigned b t = true) : Interior b.1 t := by
  obtain ⟨⟨u,w⟩,mem,eq⟩ := List.any_eq_true.mp h
  have eq' : u = t := beq_iff_eq.mp eq
  subst u
  exact ⟨w,weights_ok b hb _ mem⟩

private theorem zero (ts : List Tet) (b : Block) (hb : b ∈ probes)
    (empty : ∀ t ∈ ts, ¬ Interior b.1 t) : total (charge b) ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have no : assigned b t ≠ true := fun h => empty t (.head _) (charged_inside hb h)
    rw [total,ih (fun u hu => empty _ (.tail _ hu)),charge,if_neg no,Int.add_zero]

theorem count_one {T : List Tet} (disjoint : Disjoint T) {b : Block} (hb : b ∈ probes) :
    total (charge b) T ≤ 1 := by
  induction T with
  | nil => rw [total]; decide
  | cons t ts ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp disjoint
    rw [total,charge]
    split
    next hit =>
      rw [zero ts b hb (fun u hu => sep u hu b.1 (charged_inside hb hit))]
      decide
    next =>
      rw [Int.zero_add]
      exact ih tail

theorem bound_rows {T : List Tet} (disjoint : Disjoint T)
    (rows : List Block) (valid : ∀ b ∈ rows, b ∈ probes) :
    total (fun b => total (charge b) T) rows ≤ rows.length := by
  induction rows with
  | nil => rw [total]; decide
  | cons b rows ih =>
    have first := count_one disjoint (valid b (.head _))
    have tail := ih (fun r hr => valid r (.tail _ hr))
    rw [total,List.length_cons]
    omega

theorem assigned_sum (T : List Tet) (valid : ∀ t ∈ T, Sorted t) :
    total slots T = total (fun b => total (charge b) T) probes := by
  induction T with
  | nil =>
    have z (rows : List Block) : total (fun b => total (charge b) []) rows = 0 := by
      induction rows with
      | nil => rfl
      | cons b rest ih => rw [total,ih,total,Int.zero_add]
    exact (z probes).symm
  | cons t ts ih =>
    have add (rows : List Block) :
        total (fun b => total (charge b) (t::ts)) rows =
          total (fun b => charge b t) rows + total (fun b => total (charge b) ts) rows := by
      induction rows with
      | nil => rfl
      | cons b rest step =>
        rw [total,step,total,total,total]
        omega
    have h : slots t = total (fun b => charge b t) probes :=
      beq_iff_eq.mp (List.all_eq_true.mp charges_ok t (sorted_mem (valid t (.head _))))
    rw [add,total,h,ih (fun u hu => valid u (.tail _ hu))]

theorem at_most_nine {T : List Tet} (valid : ∀ t ∈ T, Sorted t) (disjoint : Disjoint T) :
    total slots T ≤ 9 := by
  have bound := bound_rows disjoint probes (fun _ h => h)
  rw [nine] at bound
  rw [assigned_sum _ valid]
  exact bound

theorem no_path_clique {T : List Tet} (valid : ∀ t ∈ T, Sorted t)
    (disjoint : Disjoint T) : ¬ Hamilton (allowed touches) (allNodes T marks) := by
  intro path
  have low : 2*(marks.length : Int) - 2 ≤ total slots T :=
    needed (fun _ _ edge => edge) path
  rw [count.2.2] at low
  have high := at_most_nine valid disjoint
  omega

theorem no_path {T : List Tet} (valid : ∀ t ∈ T, Sorted t) (disjoint : Disjoint T) :
    ¬ Hamilton adjacency (allNodes T marks) := by
  rintro ⟨xs,perm,nd,chain⟩
  exact no_path_clique valid disjoint ⟨xs,perm,nd,walk_mono weak chain⟩

theorem no_path_expanded {β : Type} {T : List Tet} {external : List β} {tag : β → Mark}
    {edge : Node Tet β → Node Tet β → Prop} (valid : ∀ t ∈ T, Sorted t)
    (disjoint : Disjoint T) (all : AllMarks tag external) (law : Respects tag edge) :
    ¬ Hamilton edge (allNodes T external) :=
  expand_obstruction (no_path_clique valid disjoint) all law

#print axioms weights_ok
#print axioms charges_ok
#print axioms count_one
#print axioms at_most_nine
#print axioms no_path_clique
#print axioms no_path
#print axioms no_path_expanded

end EightPoints.Packing
