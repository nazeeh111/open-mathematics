import WeaveBalance

/-! An even marker lowers the odd boundary level by two. Between successive markers only the nondecreasing condition is needed. -/
namespace Morgan.DiskWords
open Sweep

variable {a b : Pulse} {x y z t : List Pulse} {l u k : Int}

def Pulse.width (a : Pulse) : Int := if pos a.h then 1 else 0
def Pulse.before (a : Pulse) := a.h + a.width
def Pulse.after (a : Pulse) := a.h - a.width

def Slope : Int → Int → List Pulse → Prop
  | l,u,[] => l≤u
  | l,u,a::x => l≤a.before ∧ Slope a.after u x

theorem slope_app : Slope l u (x++y) ↔ ∃ k, Slope l k x ∧ Slope k u y := by
  induction x generalizing l with
  | nil =>
    simp only [List.nil_append,Slope]
    constructor
    · exact fun h => ⟨l,Int.le_refl _,h⟩
    rintro ⟨k,b,t⟩
    cases y with
    | nil => exact Int.le_trans b t
    | cons a y => exact ⟨Int.le_trans b t.1,t.2⟩
  | cons a x ih =>
    simp only [List.cons_append,Slope,ih]
    constructor
    · rintro ⟨a,⟨k,b,d⟩⟩
      exact ⟨k,⟨a,b⟩,d⟩
    rintro ⟨k,⟨a,b⟩,d⟩
    exact ⟨a,k,b,d⟩

def OddList (x : List Pulse) := ∀ a ∈ x, pos a.h=false ∧ a.mark<2

theorem OddList.drop (h : OddList (a::x)) : OddList x :=
  fun b t => h b (List.mem_cons_of_mem a t)

theorem OddList.first (h : OddList (a::x)) : pos a.h=false ∧ a.mark<2 :=
  h _ List.mem_cons_self

theorem OddList.append (f : OddList x) (g : OddList y) : OddList (x++y) :=
  fun a h => (List.mem_append.mp h).elim (f a) (g a)

theorem OddList.self (f : OddList x) : Weave x x := by
  induction x with
  | nil => exact .nil
  | cons a x ih => exact Weave.app (.bare f.first.2) (ih f.drop)

theorem OddList.bounds (f : OddList x) (s : Slope l u x) : l≤u := by
  induction x generalizing l with
  | nil => exact s
  | cons a x ih =>
    have e := ih f.drop s.2
    have w := s.1
    simp [Pulse.before,Pulse.after,Pulse.width,f.first.1] at e w
    omega

theorem OddList.in_range (f : OddList x) (s : Slope l u x) (m : a ∈ x) :
    l≤a.h ∧ a.h≤u := by
  induction x generalizing l with
  | nil => contradiction
  | cons b x ih =>
    have w : b.width=0 := by simp [Pulse.width,f.first.1]
    have q := s.1
    simp [Pulse.before,w] at q
    have p := s.2
    simp [Pulse.after,w] at p
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨q,f.drop.bounds p⟩
    have t := ih f.drop p h
    omega

theorem Slope.loosen (s : Slope l u x) (h : k≤l) : Slope k u x := by
  cases x with
  | nil => exact Int.le_trans h s
  | cons a x => exact ⟨Int.le_trans h s.1,s.2⟩

theorem OddList.val (f : OddList x) (m : a ∈ x) : a.val=1 ∨ a.val= -1 := by
  obtain ⟨p,q⟩ := f _ m
  simp only [Pulse.val,unit,p,if_pos q,Bool.false_eq_true,if_false,sign]
  split <;> omega

theorem OddList.link (f : OddList (a::b::x)) (s : Slope l u (a::b::x))
    (q : u≤l+2) (e : a.val≠b.val) : Together a b := by
  obtain ⟨p,m⟩ := f.first
  obtain ⟨r,n⟩ := f.drop.first
  have i := s.1
  have j := s.2.1
  have k := f.drop.drop.bounds s.2.2
  simp only [Pulse.before,Pulse.after,Pulse.width,p,r,Bool.false_eq_true,if_false,
    Int.add_zero,Int.sub_zero] at i j k
  refine ⟨m,n,.inr ⟨p,?_,?_⟩⟩
  · intro t
    exact e (by rw [Pulse.val,Pulse.val,p,r,t])
  simp [pos] at p r
  omega

end Morgan.DiskWords
