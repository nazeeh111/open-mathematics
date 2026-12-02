import Central136

namespace Descent136
open SignParity Golay Central136

def embed (r o i : Nat) : Nat := o+i+r*(i/r)
def shifts (r k : Nat) : List Nat :=
  let a := k+r*(k/r)
  [a,a+r]
def oldEdges (s k : Nat) := edges s 0 k (List.range (136-k))
def newEdges (r o k : Nat) := (List.range (68-k)).map fun j => (embed r o j,embed r o (j+k))
private def weight (f : Row) (es : List Edge) := (es.map fun e => f e.1*f e.2).sum

private theorem cat (f : Row) (a b : List Edge) :
    weight f (a++b) = weight f a + weight f b := by
  induction a with
  | nil => simp [weight]
  | cons e es ih => simp [weight,Int.add_assoc] at ih ⊢; omega

private theorem same (f : Row) (a b : List Edge) (p : a.Perm b) : weight f a=weight f b := by
  induction p with
  | nil => rfl
  | cons x _ ih => simpa [weight] using congrArg (fun z => f x.1*f x.2+z) ih
  | swap x y zs => simp [weight]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem oldSum (s off k : Nat) (b : Bits) (is' : List Nat) :
    weight (sparse s off b) (edges s 0 k is') =
      (is'.map fun i => sparse s off b i * sparse s off b (i+k)).sum := by
  induction is' with
  | nil => rfl
  | cons i is' ih =>
    cases hi : s.testBit i <;> cases hj : s.testBit (i+k) <;>
      simp [sparse,edges,weight,hi,hj] at ih ⊢ <;> omega

private theorem oldZero (s : Nat) (ks : List Nat) (b : Bits)
    (hb : complementary 136 (sparse s 0 b) (sparse s 136 b))
    (ok : ∀ k ∈ ks, 0<k ∧ k<136 ∨ 136≤k) :
    weight (sparse s 0 b) (ks.flatMap (oldEdges s)) +
    weight (sparse s 136 b) (ks.flatMap (oldEdges s)) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hi := ih (fun j hj => ok j (by simp [hj]))
    have hk : weight (sparse s 0 b) (oldEdges s k) + weight (sparse s 136 b) (oldEdges s k) = 0 := by
      rcases ok k (by simp) with h|h
      · unfold oldEdges; rw [oldSum,oldSum]; exact hb k h.1 h.2
      · simp [oldEdges,show 136-k=0 by omega,edges,weight]
    rw [List.flatMap_cons,cat,cat]; omega

private def geometry (s r o : Nat) : Bool :=
  (List.range 68).all (fun i => s.testBit (embed r o i)) &&
    (List.range 67).all (fun j =>
      let ks := shifts r (j+1)
      ks.all (fun k => decide (0<k)) &&
      let d := j+1+r*((j+1)/r)
      let es := newEdges r o (j+1)
      let first := fun e : Edge => decide (e.2-e.1=d)
      (es.filter first == oldEdges s d) && (es.filter (fun e => !first e) == oldEdges s (d+r)))

private theorem compress (s r o : Nat) (good : geometry s r o=true)
    (b : Bits) (hc : complementary 136 (sparse s 0 b) (sparse s 136 b)) :
    ∃ x y, binary 68 x ∧ binary 68 y ∧ complementary 68 x y := by
  simp only [geometry,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at good
  let X := sparse s 0 b
  let Y := sparse s 136 b
  refine ⟨fun i => X (embed r o i),fun i => Y (embed r o i),?_,?_,?_⟩
  · intro i hi; simp only [X,sparse,good.1 i hi,if_true,sign]; split <;> simp
  · intro i hi; simp only [Y,sparse,good.1 i hi,if_true,sign]; split <;> simp
  · intro k hk hn
    have h := good.2 (k-1) (by omega)
    rw [show k-1+1=k by omega] at h
    have hz := oldZero s (shifts r k) b hc (by
      intro d hd; have z := h.1 d hd
      by_cases t : d<136
      · exact Or.inl ⟨z,t⟩
      · exact Or.inr (by omega))
    have he (f : Row) : corr 68 k (fun i => f (embed r o i)) = weight f (newEdges r o k) := by
      simp [corr,weight,newEdges,List.map_map,Function.comp_def]
    have hp : (newEdges r o k).Perm ((shifts r k).flatMap (oldEdges s)) := by
      simpa only [shifts,List.flatMap_cons,List.flatMap_nil,List.append_nil,h.2.1,h.2.2] using
        (List.filter_append_perm (fun e : Edge => decide (e.2-e.1=k+r*(k/r))) (newEdges r o k)).symm
    rw [he,he,same X _ _ hp,same Y _ _ hp]; exact hz

def mask (r o : Nat) :=
  (List.range 68).foldl (fun z i => z ||| 2^(embed r o i)) 0

private def configs : List (Nat × Nat × Nat) := [
  (0x5555555555555555555555555555555555,1,0),
  (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1,1),
  (0x3333333333333333333333333333333333,2,0),
  (0xcccccccccccccccccccccccccccccccccc,2,2),
  (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,0),
  (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,4),
  (0x7fffc0001ffff00007fffc0001ffff,17,0),
  (0xffff80003fffe0000ffff80003fffe0000,17,17),
  (0x3ffffffff000000003ffffffff,34,0),
  (0xffffffffc00000000ffffffffc00000000,34,34),
  (0xfffffffffffffffff,68,0),
  (0xfffffffffffffffff00000000000000000,68,68)]

def params := configs.map Prod.snd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem regularGeometry :
    configs.all (fun (s,r,o) => decide (mask r o=s) && geometry s r o)=true := by decide +kernel

theorem regular_descends (r o : Nat) (hr : (r,o) ∈ params)
    (x y : Row) (hx : binary 136 x) (hy : binary 136 y) (hc : complementary 136 x y)
    (hm : ∀ i, i<136 → (mask r o).testBit i = decide (x i=y i)) :
    ∃ a b, binary 68 a ∧ binary 68 b ∧ complementary 68 a b := by
  obtain ⟨bits,hb⟩ := common _ (by decide) _ _ _ hx hy hc hm
  obtain ⟨⟨s,r',o'⟩,hc',he⟩ := List.mem_map.mp hr
  change (r',o')=(r,o) at he
  cases he
  have hg := List.all_eq_true.mp regularGeometry _ hc'
  change (decide (mask r o=s) && geometry s r o) = true at hg
  obtain ⟨hs,good⟩ := Bool.and_eq_true _ _ |>.mp hg
  rw [← of_decide_eq_true hs] at good
  exact compress _ r o good bits hb

#print axioms regular_descends
end Descent136
