import KernelPhase
import KernelParallel

/-! Parallel schedule for each merge. At height H the number of
whole transfers needed in either direction is at most H/(ab). -/
namespace PalletLoading.Waste.Relay.Parallel
open Phase

variable {a b m H : ℕ} {X Y : List ℕ} {u v : Bands}

def delay (m : ℕ) := 4*m+4

theorem drop_wide (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (pre post Y : List ℕ) (k i m : ℕ) (size : post.length≤m) (side : a≤m) :
    Both a b (canon b (pre++(List.replicate b i++post)) Y k)
      (canon b (pre++post) Y (k+1)) (delay m) := by
  have f := (convert ha hb cop i 0).right (Wide post)
  have g := merge ha hb cop post (List.replicate a 0)
  have j := (convert ha hb cop 0 0).back.left (Wide post)
  have h := ((f.join g).join j).left (Wide pre)
  have whole := (h.right (Wide (List.replicate (k*b) 0))).right (Tall Y)
  have time : 2+2*((List.replicate a (0:ℕ)).length+post.length)+2≤delay m := by
    rw [List.length_replicate]
    unfold delay
    omega
  have eq : List.replicate ((k+1)*b) (0:ℕ) =
      List.replicate b 0++List.replicate (k*b) 0 := by
    rw [List.replicate_append_replicate,Nat.succ_mul,add_comm b]
  simpa only [canon,eq,Wide,List.map_append,List.append_assoc] using whole.pad time

theorem drop_tall (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (pre post X : List ℕ) (k i m : ℕ) (size : pre.length≤m) (side : b≤m) :
    Both a b (canon b X (pre++(List.replicate a i++post)) k)
      (canon b X (pre++post) (k+1)) (delay m) := by
  have f := (convert ha hb cop 0 i).back.left (Tall pre)
  have g := merge ha hb cop (List.replicate b 0) pre
  have h := (f.join g).right (Tall post)
  have whole := h.left (Wide X++Wide (List.replicate (k*b) 0))
  have time : 2+2*(pre.length+(List.replicate b (0:ℕ)).length)≤delay m := by
    rw [List.length_replicate]
    unfold delay
    omega
  have eq : List.replicate ((k+1)*b) (0:ℕ) =
      List.replicate (k*b) 0++List.replicate b 0 := by
    rw [List.replicate_append_replicate,Nat.succ_mul]
  simpa only [canon,eq,Wide,Tall,List.map_append,List.append_assoc] using whole.pad time

private theorem clear_w (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (h : Reduces b (wides u) X) (size : u.length≤m) (sa : a≤m) :
    ∃ k, X.length+k*b=(wides u).length ∧
      Both a b (canon b (wides u) (talls u) 0) (canon b X (talls u) k) (k*delay m) := by
  induction h with
  | refl => exact ⟨0,by simp,by rw [zero_mul]; exact Both.same _⟩
  | tail _ one ih =>
    obtain ⟨k,eq,h⟩ := ih
    cases one with
    | block pre post i =>
      have bound : post.length≤m := by
        have lim := lengths u
        simp only [List.length_append,List.length_replicate] at eq
        omega
      refine ⟨k+1,?_,?_⟩
      · simp only [List.length_append,List.length_replicate,Nat.succ_mul] at eq ⊢
        omega
      · rw [Nat.succ_mul]
        exact h.join (drop_wide ha hb cop pre post (talls u) k i m bound sa)

private theorem clear_t (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (h : Reduces a (talls u) Y) (size : u.length≤m) (sb : b≤m) (X : List ℕ) (k : ℕ) :
    ∃ j, Y.length+j*a=(talls u).length ∧
      Both a b (canon b X (talls u) k) (canon b X Y (k+j)) (j*delay m) := by
  induction h with
  | refl => exact ⟨0,by simp,by rw [zero_mul]; exact Both.same _⟩
  | tail _ one ih =>
    obtain ⟨j,eq,h⟩ := ih
    cases one with
    | block pre post i =>
      have bound : pre.length≤m := by
        have lim := lengths u
        simp only [List.length_append,List.length_replicate] at eq
        omega
      refine ⟨j+1,?_,?_⟩
      · simp only [List.length_append,List.length_replicate,Nat.succ_mul] at eq ⊢
        omega
      · rw [Nat.succ_mul]
        exact h.join (drop_tall ha hb cop pre post X (k+j) i m bound sb)

def time (m q : ℕ) := 2*m + q*delay m

theorem normalize (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (f : Reduces b (wides u) X) (g : Reduces a (talls u) Y)
    (size : u.length≤m) (sa : a≤m) (sb : b≤m) (tall : height a b u=H) :
    ∃ k, X.length*a+Y.length*b+k*(a*b)=height a b u ∧
      Both a b u (canon b X Y k) (time m (H/(a*b))) := by
  obtain ⟨k,eq,p⟩ := clear_w ha hb cop f size sa
  obtain ⟨j,eq',q⟩ := clear_t ha hb cop g size sb X k
  have t : Both a b u (canon b (wides u) (talls u) 0) (2*u.length) := by
    simpa [canon,Wide] using arrange ha hb cop u
  have capacity : X.length*a+Y.length*b+(k+j)*(a*b)=height a b u := by
    rw [height,← eq,← eq']
    ring
  have count : k+j≤H/(a*b) := (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr (by omega)
  refine ⟨k+j,capacity,(t.join (p.join q)).pad ?_⟩
  · unfold time
    rw [← add_mul k j]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ size)
      (Nat.mul_le_mul_right _ count)

def duration (a b H : ℕ) := 2*time (H/a+b) (H/(a*b))

theorem connect (ha : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (left : height a b u=H) (right : height a b v=H)
    (f : PhaseEquivalent b (wides u) (wides v))
    (g : PhaseEquivalent a (talls u) (talls v)) :
    Both a b u v (duration a b H) := by
  have hb := ha.trans_le ab
  let m := H/a+b
  have sa : a≤m := ab.trans (Nat.le_add_left _ _)
  have sb : b≤m := Nat.le_add_left _ _
  have bound (w : Bands) (eq : height a b w=H) : w.length≤m := by
    apply le_trans _ (Nat.le_add_right (H/a) b)
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [← lengths w,add_mul,← eq,height]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ab)
  have su := bound _ left
  have sv := bound _ right
  obtain ⟨X,fx,fy⟩ := common f
  obtain ⟨Y,gx,gy⟩ := common g
  obtain ⟨k,ek,p⟩ := normalize ha hb cop fx gx su sa sb left
  obtain ⟨j,ej,q⟩ := normalize ha hb cop fy gy sv sa sb right
  have eq : k=j := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by omega)
  subst j
  exact (p.join q.back).pad (by unfold duration m; omega)

#print axioms normalize
#print axioms connect
end PalletLoading.Waste.Relay.Parallel
