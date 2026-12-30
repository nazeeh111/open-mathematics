import Angles

/-! Removing every flat vertex of degree two from a tree of unit edges.
    All constraints on a Raw visit are on the angles of entire vertices.
    There is no edge-interior comparison in the input. -/
namespace Nets
open Plan

def Full (w : Word) (s : Int) (p : Plan) :=
  angle w s p = 3 ∨ angle w s p = 4

def Raw (w : Word) (s : Int) : Plan → Prop
  | stop => -1 ≤ w s ∧ w s ≤ 1
  | visit k b t => k=1 ∧ -1 ≤ w s ∧ w s ≤ 1 ∧ Full w (s+1) b ∧
     Raw w (s+1) b ∧ Raw w (s+1+b.width+1) t

def chain : Nat → Plan → Plan
  | 0, b => b
  | k+1, b => visit 1 (chain k b) stop

def expand : Plan → Plan
  | stop => stop
  | visit k b t => visit 1 (chain (k-1) (expand b)) (expand t)

structure Reduced (w : Word) (s : Int) (p q : Plan) : Prop where
  sectors : SectorList w s q
  length : q.width=p.width
  count : sons q = sons p
  measure : excess w s q = excess w s p
  inverse : expand q = p

variable {w : Word} {s : Int} {b t p q y r : Plan} {k : Nat}

theorem visitAngle (w : Word) (s : Int) (b t : Plan) (k : Nat) :
    angle w s (visit k b t) = 2-w s + angle w (s+k+b.width+k) t := by
  unfold angle
  rw [excess,sons]
  omega

theorem stopAngle (w : Word) (s : Int) : angle w s stop = 2-w s := by
  unfold angle
  rw [excess,sons]
  omega

theorem Reduced.angleEq (h : Reduced w s p q) : angle w s q=angle w s p := by
  unfold angle
  rw [h.measure,h.count]

theorem Reduced.keep (a : w s≤1) (b0 : Reduced w (s+1) b y)
    (t0 : Reduced w (s+1+b.width+1) t r) (v : vertex w (s+1) y) :
    Reduced w s (visit 1 b t) (visit 1 y r) := by
  have n : s+↑(1:Nat)=s+1 := by omega
  have endEq : s+↑(1:Nat)+y.width+↑(1:Nat)=s+1+b.width+1 := by
    rw [b0.length]; omega
  constructor
  · rw [SectorList, endEq,n]
    exact ⟨a,by decide,fun _ i j => by omega,v,b0.sectors,t0.sectors⟩
  · simp [width,b0.length,t0.length]
  · simp [sons,t0.count]
  · rw [excess,excess,endEq, t0.measure]
    simp
  · simp [expand,chain,b0.inverse,t0.inverse]

theorem Reduced.skip (a : w s≤1) (b0 : Reduced w (s+1) b (visit k y stop))
    (t0 : Reduced w (s+1+b.width+1) t r) (flat : angle w (s+1) (visit k y stop)=4) :
    Reduced w s (visit 1 b t) (visit (k+1) y r) := by
  have ln := b0.length
  rw [width,width] at ln
  have en : s+↑(k+1:Nat)+y.width+↑(k+1:Nat)=s+1+b.width+1 := by omega
  have eq : s+↑(k+1:Nat) = s+1+k := by omega
  have sec := b0.sectors
  rw [SectorList] at sec
  obtain ⟨_,pos,can,v,h,_⟩ := sec
  rw [visitAngle,stopAngle] at flat
  constructor
  · rw [SectorList,en]
    refine ⟨a, by omega, ?_, eq.symm ▸ v, eq.symm ▸ h,t0.sectors⟩
    intro i li hi
    by_cases e : i=1
    · subst i
      rw [show s+1+b.width+1-1=s+1+k+y.width+k by omega]
      omega
    · have c := can (i-1) (by omega) (by omega)
      rwa [show s+1+(i-1)=s+i by omega,
           show s+1+k+y.width+k-(i-1)=s+1+b.width+1-i by omega] at c
  · rw [width,width,t0.length]; omega
  · simp [sons,t0.count]
  · rw [excess,excess,en,t0.measure]
    simp
  · have b1 := b0.inverse
    rw [expand,expand] at b1
    have h' : chain k (expand y) = b := by
      rw [← b1]
      have eqk : k=k-1+1 := by omega
      conv => lhs; rw [eqk,chain]
    rw [expand, Nat.add_sub_cancel, t0.inverse,h']

theorem compress (p : Plan) (h : Raw w s p) : ∃ q, Reduced w s p q := by
  induction p generalizing s with
  | stop => exact ⟨stop,(by rw [Raw] at h; exact ⟨by rw [SectorList]; exact h.2,rfl,rfl,rfl,rfl⟩)⟩
  | visit k b t ib it =>
    rw [Raw] at h
    obtain ⟨rfl,_,a,full,bh,th⟩ := h
    obtain ⟨y,b0⟩ := ib bh
    obtain ⟨r,t0⟩ := it th
    by_cases v : vertex w (s+1) y
    · exact ⟨_,Reduced.keep a b0 t0 v⟩
    have fl : angle w (s+1) y=4 := by
      unfold Full at full
      exact (b0.angleEq.symm ▸ full : angle w (s+1) y=3 ∨ angle w (s+1) y=4).resolve_left
        (fun a => v (Or.inl a))
    have ss : sons y < 2 := Nat.lt_of_not_le (fun l => v (Or.inr ⟨fl,l⟩))
    cases y with
    | stop =>
      rw [stopAngle] at fl
      have first : -1 ≤ w (s+1) := by
        -- The 4-quadrant flat leaf is excluded by the boundary lower bound.
        have same := b0.inverse
        rw [expand] at same
        subst b
        rw [Raw] at bh
        exact bh.1
      omega
    | visit l y z =>
      cases z with
      | stop => exact ⟨_, Reduced.skip a b0 t0 fl⟩
      | visit => simp [sons] at ss; omega

def RawLeaf (w : Word) (s : Int) : Plan → Prop
  | visit 1 b stop => w s = -1 ∧ w (s+1+b.width+1) = -1 ∧ Raw w s (visit 1 b stop)
  | _ => False

theorem compressLeaf (h : RawLeaf w s p) :
    ∃ q, LeafWalk w s q ∧ q.width=p.width ∧ expand q=p := by
  cases p with
  | stop => simp [RawLeaf] at h
  | visit k b t =>
    cases k with
    | zero => simp [RawLeaf] at h
    | succ k =>
      cases k with
      | succ => simp [RawLeaf] at h
      | zero =>
        cases t with
        | visit => simp [RawLeaf] at h
        | stop =>
          rw [RawLeaf] at h
          obtain ⟨a,z,r⟩ := h
          obtain ⟨q,b0⟩ := compress _ r
          refine ⟨q,?_,b0.length,b0.inverse⟩
          have c := b0.count
          have d := b0.length
          have hq := b0.sectors
          cases q with
          | stop => simp [sons] at c
          | visit l y t =>
            cases t with
            | visit => simp [sons] at c
            | stop =>
              rw [LeafWalk]
              simp only [width] at d
              exact ⟨a,by rwa [show s+l+y.width+l=s+1+b.width+1 by omega],hq⟩

theorem raw_bound (w F : Word) (P : Nat) (hf : Prim w F)
    (turn : ∀ s, F (s+P)-F s=4) :
    Few cap13 (fun t : Placement =>
      0 ≤ t.s ∧ t.s < (P:Int) ∧ t.p.width=P ∧ RawLeaf w t.s t.p) := by
  apply (sector_bound w F P hf turn).image (fun t => ⟨t.s,expand t.p⟩)
  rintro t ⟨a,b,c,h⟩
  obtain ⟨q,v,d,k⟩ := compressLeaf h
  exact ⟨⟨t.s,q⟩,⟨a,b,d.trans c,v⟩,by simp [k]⟩

#print axioms raw_bound
end Nets
