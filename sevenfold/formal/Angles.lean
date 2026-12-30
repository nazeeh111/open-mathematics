import Constants
/-! From grid sectors to the uniform tour theorem.
Turns are measured in quarter turns. The integrated turn F satisfies
F(t+1)=F(t)+w(t), with the end of each interval excluded from this sum.
A vertex with c visits has c+1 sectors when it has a parent. Each sector
uses 2-w quadrants. The statistic excess counts quadrants after the first
one in each sector. A vertex of degree 1 or 2 must be a cuboid corner.
The outermost root is treated separately, by starting at a leaf. -/
namespace Nets
open Plan

def sons : Plan → Nat
  | stop => 0
  | visit _ _ t => 1 + sons t

def excess (w : Word) (s : Int) : Plan → Int
  | stop => 1 - w s
  | visit k b t => 1 - w s + excess w (s+k+b.width+k) t

def angle (w : Word) (s : Int) (p : Plan) :=
  (sons p : Int) + 1 + excess w s p

def vertex (w : Word) (s : Int) (p : Plan) : Prop :=
  angle w s p = 3 ∨ (angle w s p = 4 ∧ sons p ≥ 2)

/-- A list of visits. Its parent sector list is allowed to be incomplete.
    Each child must have a complete 3- or 4-quadrant link after compression. -/
def SectorList (w : Word) (s : Int) : Plan → Prop
  | stop => w s ≤ 1
  | visit k b t =>
    w s ≤ 1 ∧ k>0 ∧
    (∀ i : Int, 0 < i → i < k → w (s+i)+w (s+k+b.width+k-i)=0) ∧
    vertex w (s+k) b ∧ SectorList w (s+k) b ∧ SectorList w (s+k+b.width+k) t

def Prim (w F : Word) := ∀ t, F (t+1)=F t+w t

def total (w F : Word) (s : Int) (p : Plan) : Int :=
  F (s+p.width) - F s + w (s+p.width)

variable {w F : Word} {s : Int} {k : Nat} {p b t : Plan}

theorem pairedIntegral (hf : Prim w F)
    (pos : k>0) (can : ∀ i : Int, 0<i → i<k → w (s+i)+w (s+k+b.width+k-i)=0) :
    F (s+k+b.width+k) - F s = total w F (s+k) b + w s := by
  let z := s+k+b.width+k
  have bal : ∀ d : Nat, d<k → F (s+1+d) - F (s+1) + F z - F (z-d) = 0 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro h
      have a := ih (by omega)
      have f := hf (s+1+d)
      have g := hf (z-(↑d+1))
      rw [show z-(↑d+1)+1 = z-d by omega] at g
      have c := can (↑d+1) (by omega) (by omega)
      change w (s+(↑d+1))+w (z-(↑d+1))=0 at c
      rw [show s+(↑d+1)=s+1+d by omega] at c
      rw [show (↑(d+1:Nat):Int)=↑d+1 by omega,show s+1+(↑d+1) = s+1+d+1 by omega]
      omega
  have h := bal (k-1) (by omega)
  rw [show s+1+↑(k-1:Nat)=s+k by omega,
      show z-↑(k-1:Nat)=s+k+b.width+1 by unfold z; omega] at h
  have a := hf s
  have b' := hf (s+k+b.width)
  unfold total
  unfold z at h
  omega

theorem total_visit (hf : Prim w F) (pos : k>0)
    (can : ∀ i : Int, 0<i → i<k → w (s+i)+w (s+k+b.width+k-i)=0) :
    total w F s (visit k b t) =
    w s + total w F (s+k) b + total w F (s+k+b.width+k) t := by
  have h := pairedIntegral (b:=b) hf pos can
  unfold total at *
  rw [width,show s+↑(k+b.width+k+t.width) = s+k+b.width+k+t.width by omega]
  omega

theorem ends (h : SectorList w s p) :
    1 - w s ≤ excess w s p ∧
    1 - w (s+p.width) ≤ excess w s p ∧ 0 ≤ excess w s p := by
  induction p generalizing s with
  | stop =>
    simp only [SectorList,width,excess,Int.ofNat_zero,Int.add_zero] at *
    omega
  | visit k b t _ ih =>
    rw [SectorList] at h
    obtain ⟨lo,_,_,_,_,a⟩ := h
    have g := ih a
    rw [width,excess,show s+↑(k+b.width+k+t.width) = s+k+b.width+k+t.width by omega]
    omega

theorem cap (h : SectorList w s p) (v : vertex w s p) :
    (sons p : Int) + 2*excess w s p ≤ 4 := by
  have a := (ends h).2.2
  unfold vertex angle at v
  omega

theorem pair (h : SectorList w s p) (v : vertex w s p) :
    w s + w (s+p.width) ≠ 0 := by
  cases p with
  | stop =>
    simp only [vertex,angle,sons,excess,width,Int.ofNat_zero,Int.add_zero] at v ⊢
    omega
  | visit k b t =>
    rw [SectorList] at h
    have e := ends h.2.2.2.2.2
    simp only [vertex,angle,sons,excess,Int.ofNat_add,Int.ofNat_one] at v
    rw [width,show s+↑(k+b.width+k+t.width) = s+k+b.width+k+t.width by omega]
    omega

theorem partialCount (hf : Prim w F) (h : SectorList w s p) :
    (p.size : Int)+2 ≤ 2*total w F s p + sons p + 2*excess w s p := by
  induction p generalizing s with
  | stop => simp [size,total,sons,excess,width]; omega
  | visit k b t ib it =>
    rw [SectorList] at h
    obtain ⟨_,pos,can,v,cb,ct⟩ := h
    have a := ib cb
    have b' := cap cb v
    have c := it ct
    rw [size,sons,excess,total_visit (b:=b) hf pos can]
    omega

theorem branchFits (h : SectorList w s p)
    (he : p ≠ stop → excess w s p ≤ 1) : Fits w s p := by
  induction p generalizing s with
  | stop => simp [Fits]
  | visit k b t ib it =>
    rw [SectorList] at h
    obtain ⟨a,pos,can,v,cb,ct⟩ := h
    have e := he (by simp)
    rw [excess] at e
    rw [Fits]
    have pairT := (ends ct).1
    refine ⟨⟨by omega,by omega,by omega,by omega,pair cb v,
       fun i r u => can i r (by omega)⟩,ib cb ?_,it ct (fun _ => by omega)⟩
    intro ne
    unfold vertex angle at v
    have ss : sons b ≥ 1 := by cases b <;> simp_all [sons]
    omega

/-- Start the complete walk at a leaf. There is exactly one initial visit.
    The first and last positions are two names for the same three-square sector. -/
def LeafWalk (w : Word) (s : Int) : Plan → Prop
  | visit k b stop =>
    w s = -1 ∧ w (s+k+b.width+k) = -1 ∧ SectorList w s (visit k b stop)
  | _ => False

theorem thirteen (hf : Prim w F) (h : LeafWalk w s p)
    (turn : F (s+p.width) - F s = 4) :
    p.size ≤ 13 ∧ Fits w s p := by
  cases p with
  | stop => simp [LeafWalk] at h
  | visit k b t =>
    cases t with
    | visit l u r => simp [LeafWalk] at h
    | stop =>
      rw [LeafWalk,SectorList] at h
      obtain ⟨first,last,_,pos,cancel,v,cb,_⟩ := h
      have a := partialCount hf cb
      have d := cap cb v
      have f := pairedIntegral (b:=b) hf pos cancel
      rw [width,width,show s+↑(k+b.width+k+0) = s+k+b.width+k by omega] at turn
      refine ⟨by rw [size,size]; omega,?_⟩
      rw [Fits]
      refine ⟨⟨by omega,by omega,by omega,by omega,pair cb v,
        fun i r u => cancel i r (by omega)⟩,branchFits cb ?_,by simp [Fits]⟩
      intro ne
      unfold vertex angle at v
      have ss : sons b ≥ 1 := by cases b <;> simp_all [sons]
      omega

/-- The bound does not depend on the paper or its perimeter. -/
theorem sector_bound (w F : Word) (P : Nat) (hf : Prim w F)
    (turn : ∀ s, F (s+P)-F s=4) :
    Few cap13 (fun t : Placement =>
      0 ≤ t.s ∧ t.s < (P:Int) ∧ t.p.width=P ∧ LeafWalk w t.s t.p) := by
  apply (all_tours P w).mono (Nat.le_refl _)
  rintro t ⟨a,b,c,h⟩
  have u := thirteen hf h (by rw [c]; exact turn _)
  exact ⟨u.1,u.2,a,by omega,c⟩

#print axioms sector_bound
end Nets
