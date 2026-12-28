import InteriorProjection

/-! Any descendant reached without passing another central positive
step has the same pair of projected cuts, up to exchanging arms. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h x y m : Nat}

def Unbroken (r : Road) (p k : Nat) :=
  r.touch p k ∧ ∀ h, r.Central h → r.transit p h → ¬r.touch h k

def PairedCuts (r : Road) (p k : Nat) :=
  (∀ x, limb p x → ∃ y, limb k y ∧ r.AgreeOnCentral x y) ∧
  (∀ y, limb k y → ∃ x, limb p x ∧ r.AgreeOnCentral x y)

theorem AgreeOnCentral.trans (a : r.AgreeOnCentral x y)
    (b : r.AgreeOnCentral y m) : r.AgreeOnCentral x m :=
  fun _ t => (a _ t).trans (b _ t)

theorem PairedCuts.trans (a : r.PairedCuts p k) (b : r.PairedCuts k q) :
    r.PairedCuts p q := by
  constructor
  · intro x f
    obtain ⟨y,g,v⟩ := a.1 _ f
    obtain ⟨m,w,e⟩ := b.1 _ g
    exact ⟨m,w,v.trans e⟩
  intro m w
  obtain ⟨y,g,e⟩ := b.2 _ w
  obtain ⟨x,f,v⟩ := a.2 _ g
  exact ⟨x,f,v.trans e⟩

theorem Direct.paired (d : r.Direct p k) (c : r.Core)
    (a : r.Branch p) (l : k<r.len) (w : ¬r.Central k) :
    r.PairedCuts p k := by
  constructor
  · intro x f
    obtain ⟨y,g,v⟩ := d.1.both f
    exact ⟨y,g,Door.project ⟨a.within,l,a.pulse,d,f,g,v⟩ c w⟩
  intro y g
  obtain ⟨x,f,v⟩ := d.1.covered g
  exact ⟨x,f,Door.project ⟨a.within,l,a.pulse,d,f,g,v⟩ c w⟩

theorem Unbroken.paired (w : r.Unbroken p k) (c : r.Core)
    (a : r.Branch p) (l : k<r.len) : r.PairedCuts p k := by
  generalize e : r.spanSize p=n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rcases w.1 with eq|d
    · subst k
      exact ⟨fun x g => ⟨x,g,fun _ _ => rfl⟩,fun x g => ⟨x,g,fun _ _ => rfl⟩⟩
    obtain ⟨j,b,v,g⟩ := c.good.first_branch l d
    have no : ¬r.Central j := fun s => w.2 j s v.1 g
    have z : r.Unbroken j k := ⟨g,fun _ f h => w.2 _ f (v.1.trans h)⟩
    have u := c.good.smaller_span b v.1
    exact (v.paired c a b no).trans
      (ih _ (by omega : r.spanSize j<n) z ⟨b,c.good.child a.within b a.pulse v.1.2⟩ rfl)

theorem last_central (c : r.Core) (a : r.Central p) (d : r.touch p k) :
    ∃ h, r.Central h ∧ r.touch p h ∧ r.Unbroken h k := by
  generalize e : r.spanSize p=n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases z : ∃ h, r.Central h ∧ r.transit p h ∧ r.touch h k
    · obtain ⟨h,v,x,y⟩ := z
      have m := c.good.smaller_span v.within x
      obtain ⟨q,u,t,f⟩ := ih _ (by omega : r.spanSize h<n) v y rfl
      refine ⟨_,u,.inr ?_,f⟩
      rcases t with rfl|t
      · exact x
      exact x.trans t
    exact ⟨_,a,.inl rfl,d,fun _ v x y => z ⟨_,v,x,y⟩⟩

#print axioms Unbroken.paired
#print axioms last_central
end Morgan.Bank.Road
