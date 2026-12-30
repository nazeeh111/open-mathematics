import TraceElements
import BlockCharge

/-! Free turns on the lower walk. Work with the actual increment
vectors on the selected coordinates. Forgetting a coordinate is
a homomorphism, and the two letters coincide at a deleted step. -/
namespace Morgan.Trace

open Morgan.Bank Morgan.Bank.Road

variable {r : Road} {i j k n x y : Nat} {v w u l : List Nat}

def keep (v : List Nat) (a : Letter) : Letter :=
  fun k => if k∈v then a k else 0

def top (r : Road) (v : List Nat) (i : Nat) : Letter :=
  keep v (r.increment i)

def bottom (r : Road) (v : List Nat) (i : Nat) : Letter :=
  keep v (fun k => r.increment i k - if i=k then 1 else 0)

theorem keep_zero (v : List Nat) : keep v zero=zero := by
  funext k
  simp [keep,zero]

theorem keep_back (v : List Nat) (a : Letter) : keep v (back a)=back (keep v a) := by
  funext k
  simp [keep,back]
  split <;> simp

theorem Closed.keep {l' : Path} (h : Closed l') (v : List Nat) : Closed (l'.map (keep v)) :=
  h.image _ (keep_zero _) (keep_back _)

theorem kept (f : ∀ k∈v, k∈w) (a : Letter) :
    keep v (keep w a)=keep v a := by
  funext k
  by_cases h : k∈v
  · simp [keep,h,f k h]
  simp [keep,h]

theorem at_erased (r : Road) (f : i∉v) :
    bottom r v i=top r v i := by
  funext k
  unfold bottom top keep
  by_cases b : i=k
  · subst k
    simp [f]
  simp [b]

theorem bot_off (r : Road) (e : ∀ k∈l, k∉v) :
    l.map (bottom r v)=l.map (top r v) :=
  List.map_congr_left (fun k h => at_erased r (e k h))

theorem sub_bottom (r : Road) (f : ∀ k∈v, k∈w) (l : List Nat) :
    (l.map (bottom r w)).map (keep v)=l.map (bottom r v) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact kept f _

theorem to_top (h : r.Retrace (retained v) l) : Closed (l.map (top r v)) := by
  induction h with
  | nil => exact .nil
  | @still i a =>
    have t : top r v i = zero := by
      funext k
      by_cases m : k∈v
      · simp [top,keep,zero,m,a k m]
      simp [top,keep,zero,m]
    rw [List.map_singleton,t]
    exact .still
  | @enclose i j l a _ ih =>
    have t : top r v j = back (top r v i) := by
      funext k
      by_cases m : k∈v
      · simp [top,keep,m,back,a.symm k m]
      simp [top,keep,m,back]
    simp only [List.map_append,List.map_cons,List.map_nil,t,List.cons_append]
    exact .pair _ ih
  | join _ _ ih jh => rw [List.map_append]; exact .append ih jh


#print axioms to_top

end Morgan.Trace
