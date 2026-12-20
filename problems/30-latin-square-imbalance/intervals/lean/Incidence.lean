import Margins

/-! # A single slot in the construction with changing bundles -/
namespace Balance.Groups
open Finset
variable {n w P T : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The double displacement from the center works also at even widths. -/
def offset {w : ℕ} (i : Fin w) : ℤ := 2*(i.val:ℤ)+1-w

structure Requests (c : Fin n → ι) (a : Fin n → ι → ℕ) (w : ℕ) where
  cls : Fin n → Fin w → ι
  perRow : ∀ i j, size (cls i) j = a i j
  perRank : ∀ v j, size (fun i => cls i v) j = size c j
  center : ∀ i j, ∑ v, (if cls i v = j then offset v else 0) = 0

theorem requests_of_packets (c : Fin n → ι) (a : Fin n → ι → ℕ)
    (h : Margins c a w P T)
    (g : Fin w → Fin P ⊕ Fin T)
    (hp : ∀ u, size g (.inl u)=2) (ht : ∀ u, size g (.inr u)=3)
    (hz : ∀ j, ∑ v ∈ univ.filter (fun i => g i = j), offset v = 0) :
    Nonempty (Requests c a w) := by
  obtain ⟨x,y,hx,hy,tx,ty,cell,_⟩ := h
  obtain ⟨p,tp⟩ := allocate c x hx tx
  obtain ⟨q,tq⟩ := allocate c y hy ty
  let f (i) : Fin P ⊕ Fin T → ι :=
    Sum.elim (fun k => c (p k i)) (fun k => c (q k i))
  refine ⟨⟨fun i v => f i (g v),?_,?_,?_⟩⟩
  · intro i j
    rw [size_aggregate g (f i),Fintype.sum_sum_type,← cell i j,← tp,← tq,mul_sum,mul_sum]
    simp only [f,Sum.elim_inl,Sum.elim_inr,hp,ht,mul_ite,mul_one,mul_zero]
  · intro v j
    change size (fun i => f i (g v)) j = size c j
    cases g v with
    | inl u =>
      rw [← for_perm _ (Equiv.refl _) j]
      exact for_perm c (p u) j
    | inr u =>
      rw [← for_perm _ (Equiv.refl _) j]
      exact for_perm c (q u) j
  · intro i j
    exact aggregate_zero g (f i) offset hz j

private theorem even_packets (p : ℕ) :
    ∃ g : Fin (2*p) → Fin p ⊕ Fin 0, (∀ u, size g (.inl u)=2) ∧
      (∀ u, size g (.inr u)=3) ∧
      ∀ j, ∑ v ∈ univ.filter (fun i => g i = j), offset v = 0 := by
  let g (v : Fin (2*p)) : Fin p ⊕ Fin 0 :=
    .inl ⟨min v.val (2*p-1-v.val),by omega⟩
  let lo (u : Fin p) : Fin (2*p) := ⟨u.val,by omega⟩
  let hi (u : Fin p) : Fin (2*p) := ⟨2*p-1-u.val,by omega⟩
  have diff (u : Fin p) : lo u ≠ hi u := by
    simp only [lo,hi,ne_eq,Fin.mk.injEq]; omega
  have fibre (u : Fin p) : univ.filter (fun i => g i = .inl u) = {lo u,hi u} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,g,Sum.inl.injEq,Fin.ext_iff,
      mem_insert,mem_singleton,lo,hi]
    omega
  refine ⟨g,?_,fun u => Fin.elim0 u,?_⟩
  · intro u
    unfold size
    rw [fibre]
    simp [diff]
  · rintro (u|u)
    · rw [fibre, sum_pair (diff u)]
      simp only [offset,lo,hi]
      omega
    · exact Fin.elim0 u

theorem slot_requests (c : Fin n → ι) (a : Fin n → ι → ℕ)
    (rows : ∀ i, ∑ j, a i j = w) (cols : ∀ j, ∑ i, a i j = w * size c j)
    (cells : ∀ i j, a i j=0 ∨ 100 ≤ a i j) (hw : 101 ≤ w)
    (par : w%2=0 → ∀ i j, a i j%2=0) :
    Nonempty (Requests c a w) := by
  by_cases ho : w%2=1
  · let k := (w-1)/12
    let l := ((w-1)%12)/2
    let p := 3*k+l-1
    let t := 2*k+1
    have eq : w = 12*k+1+2*l := by unfold k l; omega
    have hk : 1 ≤ k := by unfold k; omega
    have hp : p+1=3*k+l := by unfold p; omega
    have hl : l ≤ 5 := by unfold l; omega
    have ht : t=2*k+1 := rfl
    obtain ⟨g,pg,tg,hg⟩ := packet_partition k l hk hp ht eq
    have hm := odd_margins (P:=p) (T:=t) c a rows cols cells
      (by omega) (by omega) (by omega) ho
    apply requests_of_packets c a hm g pg tg
    intro j
    have he (u : Fin w) : offset u = 2*((u.val:ℤ)-(w/2:ℕ)) := by
      unfold offset; omega
    simp_rw [he]
    rw [← mul_sum,hg,mul_zero]
  · have h : ∃ p, w=2*p := ⟨w/2,by omega⟩
    obtain ⟨p,rfl⟩ := h
    obtain ⟨g,pg,tg,hg⟩ := even_packets p
    exact requests_of_packets c a (even_margins c a rows cols (par (by omega))) g pg tg hg

end Balance.Groups
