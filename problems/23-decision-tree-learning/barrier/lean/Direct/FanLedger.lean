import Direct.FanCatalog
import Direct.FanWeigh

/-! Arbitrary branching and actual propagation through the finite spectra. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

/-- The actual binary outcomes along a run may use only a prefix of
the children. At a free gate the first successful side stops the gate. -/
def bill (q a rest : ℕ) :=
  if q+a = 0 then max 1 rest else q+1+a+rest

theorem bill_ok {q a rest localCount inside : ℕ}
    (localLimit : localCount ≤ q+1+a) (childLimit : inside ≤ rest)
    (stop : q+a = 0 → 0 < localCount → inside = 0) :
    localCount + inside ≤ bill q a rest := by
  unfold bill
  split <;> omega

/-- The alphabet of attainable outputs and two integer totals. -/
structure Reg where
  out : Set ℂ
  total : ℕ
  budget : ℕ

def Reg.good (r : Reg) : Prop :=
  1 ≤ r.total ∧ r.budget ≤ 5*r.total ∧
    ∃ p : Pole, p.1 ∈ r.out ∧ p.2 ∈ r.out ∧
      (2:ℝ)^r.total ≤ (‖p.1-p.2‖/2)^2

def totalAt (l : List Reg) := (l.map Reg.total).sum
def budgetAt (l : List Reg) := (l.map Reg.budget).sum

def feeds (l : List Reg) (xs : List ℂ) :=
  List.Forall₂ (fun r x => x ∈ r.out) l xs

theorem join_vol (l : List Reg) (h : ∀ r ∈ l, r.good) :
    l.length ≤ totalAt l ∧ budgetAt l ≤ 5*totalAt l ∧
    ∃ ps : List Pole, ps.length = l.length ∧
      (2:ℝ)^(totalAt l) ≤ (volume ps)^2 ∧ (∀ xs, corner ps xs → feeds l xs) := by
  induction l with
  | nil =>
    simp only [totalAt,budgetAt,List.map_nil,List.sum_nil,List.length_nil,mul_zero]
    refine ⟨le_rfl,le_rfl,[],rfl,by simp [volume],?_⟩
    intro xs u
    cases u
    exact .nil
  | cons r l ih =>
    obtain ⟨e,x,p,pl,pr,w⟩ := h r List.mem_cons_self
    obtain ⟨a,d,ps,len,vol,hold⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [show totalAt (r::l) = r.total + totalAt l from by simp [totalAt],
      show budgetAt (r::l) = r.budget + budgetAt l from by simp [budgetAt],
      List.length_cons]
    refine ⟨by omega,by omega,p::ps,by simp [len],?_,?_⟩
    · rw [volume,mul_pow,pow_add]
      exact mul_le_mul w vol (by positivity) (sq_nonneg _)
    intro xs u
    cases u with
    | lo q => exact .cons pl (hold _ q)
    | hi q => exact .cons pr (hold _ q)

def combine (s a q : ℕ) (b : Bool) (l : List Reg) : Reg where
  out := Set.image2 (fun xs ys => reflectOut b (pass (q+1) (xs++ys)))
    {xs | feeds l xs} {ys | board s a ys}
  total := weight a l.length q + totalAt l
  budget := bill q a (budgetAt l)

/-- The arity and normalization rules for a mixed vertex. -/
def legal (s a q c : ℕ) : Prop :=
  a ≤ s ∧ 2 ≤ c+s ∧ 2*q+1 ≤ c+s ∧ (c = 0 → 1 ≤ q+a)

theorem aggregate {s a q c t d : ℕ} (_law : legal s a q c) (e : c ≤ t)
    (h : d ≤ 5*t) :
    1 ≤ weight a c q + t ∧ bill q a d ≤ 5*(weight a c q + t) := by
  obtain ⟨h0,h1⟩ := weight_enough a c q
  unfold bill
  by_cases free : weight a c q = 0
  · have := h0 free
    split <;> omega
  have := h1 free
  split <;> omega

theorem book {s a q : ℕ} (b : Bool) (l : List Reg) (law : legal s a q l.length)
    (h : ∀ r ∈ l, r.good) : (combine s a q b l).good := by
  obtain ⟨count,cap,ps,len,vol,inputs⟩ := join_vol l h
  obtain ⟨head,tail⟩ := aggregate law count cap
  obtain ⟨p,u,v,maximal⟩ := image_pair ps s a q b
  have emb : imageAt ps s a q b ⊆ (combine s a q b l).out := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,inputs x hx,y,hy,rfl⟩
  refine ⟨head,tail,p,emb u,emb v,?_⟩
  let N := ‖p.1-p.2‖/2
  have allPairs : ∀ xs ys zs ws, corner ps xs → corner ps ys →
      board s a zs → board s a ws →
      ‖pass (q+1) (xs++zs) - pass (q+1) (ys++ws)‖ ≤ 2*N := by
    intro xs ys zs ws cx cy hz hw
    have e := maximal _ ⟨xs,cx,zs,hz,rfl⟩ _ ⟨ys,cy,ws,hw,rfl⟩
    dsimp only at e
    rw [reflect_diff] at e
    rw [show 2*N = ‖p.1-p.2‖ by dsimp [N];ring]
    exact e
  have bottom : ps.length = 0 → 2 ≤ N^2 := by
    intro z
    have k := len.symm.trans z
    obtain ⟨_,m,t,h0⟩ := law
    have exist : corner ps [] := by rw [List.length_eq_zero_iff.mp z];exact .nil
    exact terminal (q := q) (a := a) (s := s) (by omega) (by omega) (h0 k)
      (fun x y hx hy => allPairs [] [] x y exist exist hx hy)
  change (2:ℝ)^(weight a l.length q + totalAt l) ≤ N^2
  rw [← len]
  exact weight_product (show 2*q+1 ≤ ps.length+s by rw [len];exact law.2.2.1) law.1 vol (by dsimp [N];positivity)
    bottom (fun u v x y hu hv hx hy => allPairs u v x y hu hv (.inl hx) (.inl hy))

end Direct.Fan
