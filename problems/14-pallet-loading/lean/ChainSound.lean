import ChainOrder
import ChainGeometry

namespace PalletLoading.ChainOrder
open Chains

variable {a b f d R T n : ℕ} {xs : List Move}

def Endpoints.layout (e : Endpoints a b f d R T xs) :
    Layout (f*b+a*R) (d*a+b*T) xs.length :=
  ⟨e.x.p,e.x.q,e.y.p,e.y.q,e.x.first,e.y.first,e.x.last,e.y.last,
    e.x.pm,e.x.qm,e.y.pm,e.y.qm,e.x.pq,e.y.pq,e.sign⟩

theorem Endpoints.div (e : Endpoints a b f d R T xs) : e.layout.Divisibility a b :=
  ⟨e.x.left,e.x.right,e.x.middle,e.y.left,e.y.right,e.y.middle⟩

def width (a b f : ℕ) (s : Move) : ℕ := ((a : ℤ)*s.1 - ↑(f*b)).natAbs
def height (a b d : ℕ) (s : Move) : ℕ := (↑(d*a) - (b : ℤ)*s.2).natAbs
def fee (a b f d : ℕ) (s : Move) := width a b f s * height a b d s

theorem Endpoints.dim (e : Endpoints a b f d R T xs) (i : Fin xs.length) :
    (e.layout.gap i).w = width a b f xs[i.val] ∧
    (e.layout.gap i).h = height a b d xs[i.val] := by
  have hx := e.x.gap i
  have hy := e.y.gap i
  simp only [layout,Layout.gap,width,height]
  omega

theorem Endpoints.total (e : Endpoints a b f d R T xs) :
    (∑ i, area (e.layout.gap i)) = (xs.map (fee a b f d)).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold area
  rw [(e.dim i).1,(e.dim i).2]
  rfl

/-- The two unsorted scalar budgets directly certify the requested real packing.
The sum in the last inequality is the total area left empty. -/
theorem pack_moves (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ xs, Sign a b f d x)
    (cost : Budgets a b R T xs)
    (mass : n*(a*b)+(xs.map (fee a b f d)).sum ≤ (f*b+a*R)*(d*a+b*T)) :
    RealPacks (f*b+a*R) (d*a+b*T) a b n := by
  obtain ⟨e⟩ := canonical_coordinates ha hb h cost
  apply e.layout.pack (Or.inl e.div) ha hb
  rwa [e.total, ((canonical_perm a b xs).map (fee a b f d)).sum_eq]

/-- Identical moves may reuse the same child packing. -/
theorem pack_moves_fill (ha : 0 < a) (hb : 0 < b) (h : ∀ x ∈ xs, Sign a b f d x)
    (cost : Budgets a b R T xs) (count : Move → ℕ)
    (child : ∀ x ∈ xs, RealPacks (width a b f x) (height a b d x) a b (count x))
    (mass : n*(a*b)+(xs.map (fee a b f d)).sum ≤
      (f*b+a*R)*(d*a+b*T)+(xs.map count).sum*(a*b)) :
    RealPacks (f*b+a*R) (d*a+b*T) a b n := by
  obtain ⟨e⟩ := canonical_coordinates ha hb h cost
  let ys := canonical a b xs
  let m (i : Fin ys.length) := count ys[i.val]
  refine e.layout.fill (Or.inl e.div) ha hb m ?_ ?_
  · intro i
    rw [(e.dim i).1,(e.dim i).2]
    exact child _ ((canonical_perm a b xs).mem_iff.mp (List.getElem_mem (l := ys) i.isLt))
  · have total : (∑ i, m i) = (xs.map count).sum :=
      (Fin.sum_univ_fun_getElem ys count).trans ((canonical_perm a b xs).map count).sum_eq
    rwa [e.total, ((canonical_perm a b xs).map (fee a b f d)).sum_eq, total]

private def moves : List Move := [(3,-5),(-2,3),(4,-2),(-7,2),(2,1),(-2,3)]

private theorem signs : ∀ x ∈ moves, Sign 3 5 1 2 x := by
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold Sign <;> decide

theorem replay504 : RealPacks 89 91 3 5 504 :=
  pack_moves (R:=28) (T:=17) (n:=504) (by decide) (by decide) signs
    ⟨⟨2,by decide,by decide⟩,⟨2,by decide,by decide⟩⟩ (by decide)

theorem replay803 : RealPacks 104 121 3 5 803 :=
  pack_moves (R:=33) (T:=23) (n:=803) (by decide) (by decide) signs
    ⟨⟨3,by decide,by decide⟩,⟨4,by decide,by decide⟩⟩ (by decide)

private def pair : List Move := [(1,-1),(-2,1)]

theorem replay48 : RealPacks 16 18 2 3 48 := by
  have h : ∀ x ∈ pair, Sign 2 3 0 0 x := by
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> unfold Sign <;> decide
  refine pack_moves_fill (R:=8) (T:=6) (n:=48) (by decide) (by decide) h
    ⟨⟨2,by decide,by decide⟩,⟨2,by decide,by decide⟩⟩ (fun x => x.1.natAbs) ?_ (by decide)
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl) <;> apply Tree.sound (by decide) (by decide) <;>
    apply Tree.flat <;> first | (unfold Grids.Aligned; decide) | decide

#print axioms pack_moves
#print axioms pack_moves_fill
#print axioms replay504
#print axioms replay803
#print axioms replay48

end PalletLoading.ChainOrder
