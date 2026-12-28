import Barrier.Cube

/-! The multiplicity count for the deterministic construction.
Different records can carry the same local input word. A guarantee
for sets of distinct words is enough, by summing over the positive
integer levels of the multiplicities. -/

open Finset
open scoped Classical
noncomputable section

namespace Direct.Mix

variable {I A B J : Type} [Fintype I] [DecidableEq A] [DecidableEq B]
    (X : I → A)

def weight (x : A) : ℕ := (univ.filter fun i => X i = x).card

def layer (S : Finset A) (k : ℕ) := S.filter (fun x => k < weight X x)

theorem tallies (S : Finset A) :
    (∑ k ∈ range (Fintype.card I), (layer X S k).card) =
      (univ.filter fun i => X i ∈ S).card := by
  rw [← sum_card_fiberwise_eq_card_filter univ S X]
  have count : ∀ k, (layer X S k).card = ∑ x ∈ S, if k < weight X x then 1 else 0 :=
    fun k => Finset.card_filter _ _
  simp_rw [count]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  change (∑ k ∈ range (Fintype.card I), if k < weight X x then 1 else 0) = weight X x
  rw [← card_filter]
  have cut : (range (Fintype.card I)).filter (fun k => k < weight X x) = range (weight X x) := by
    have cap : weight X x ≤ Fintype.card I := (card_filter_le _ _).trans (card_univ.le)
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [cut,card_range]

/-- Choose one most frequent local word for each letter. Its
multiplicity pays once at every level where the letter appears. -/
theorem keep [Nonempty A] (S : Finset A) (f : A → B) :
    ∃ K : Finset A, (∀ x ∈ K, ∀ y ∈ K, f x = f y → x = y) ∧
      ∀ k, ((layer X S k).image f).card ≤ (layer X K k).card := by
  have can : ∀ b : B, ∃ z : A, ∀ x ∈ S, f x = b →
      z ∈ S ∧ f z = b ∧ weight X x ≤ weight X z := by
    intro b
    let T := S.filter fun x => f x = b
    by_cases present : T.Nonempty
    ·
      obtain ⟨z,hz,best⟩ := exists_max_image T (weight X) present
      exact ⟨z,fun x hx val => ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,best x (mem_filter.mpr ⟨hx,val⟩)⟩⟩
    exact ⟨Classical.arbitrary A,fun x hx val => (present ⟨x,mem_filter.mpr ⟨hx,val⟩⟩).elim⟩
  choose pick maxed using can
  let K := S.filter fun x => pick (f x) = x
  refine ⟨K,?_,?_⟩
  ·
    intro x hx y hy same
    exact (mem_filter.mp hx).2.symm.trans ((congrArg pick same).trans (mem_filter.mp hy).2)
  intro k
  apply le_trans _ (card_image_le (s := layer X K k) (f := f))
  apply card_le_card
  intro b mem
  obtain ⟨x,hx,val⟩ := mem_image.mp mem
  obtain ⟨hS,heavy⟩ := mem_filter.mp hx
  obtain ⟨left,letter,high⟩ := maxed b x hS val
  have kept : pick b ∈ K := mem_filter.mpr ⟨left,congrArg pick letter⟩
  exact mem_image.mpr ⟨pick b,mem_filter.mpr ⟨kept,heavy.trans_le high⟩,letter⟩

theorem full_count :
    (∑ k ∈ range (Fintype.card I), (layer X (univ.image X) k).card) = Fintype.card I := by
  rw [tallies]
  rw [filter_eq_self.mpr (fun i hi => mem_image_of_mem X hi),card_univ]

theorem discard [Nonempty A] (f : A → B) :
    ∃ D : Finset I, (∀ i ∉ D, ∀ j ∉ D, f (X i) = f (X j) → X i = X j) ∧
      D.card ≤ ∑ k ∈ range (Fintype.card I), ((layer X (univ.image X) k).card -
        ((layer X (univ.image X) k).image f).card) := by
  let S := univ.image X
  obtain ⟨K,inj,large⟩ := keep X S f
  let E := univ.filter fun i => X i ∈ K
  refine ⟨Eᶜ,?_,?_⟩
  ·
    intro i hi j hj h
    have mem : ∀ r ∉ Eᶜ, X r ∈ K := fun r hr => (mem_filter.mp (show r ∈ E by simpa only [mem_compl, not_not] using hr)).2
    exact inj _ (mem i hi) _ (mem j hj) h
  rw [sum_tsub_distrib _ (fun _ _ => card_image_le),full_count,card_compl]
  apply Nat.sub_le_sub_left
  have step := sum_le_sum (s := range (Fintype.card I)) (fun k _ => large k)
  rw [tallies] at step
  exact step

variable [Fintype J] {u v : ℕ}

/-- The set bound for the first local code controls even a multiset
of input words. The same discarded records work for any subsequent
choice of disjoint pairs at each position. -/
theorem weighted [Nonempty A] (code : J → A → B)
    (loss : ∀ S : Finset A, S.card ≤ Fintype.card I →
      u*(∑ j, (S.card - (S.image (code j)).card)) ≤ v*S.card*Fintype.card J) :
    ∃ D : J → Finset I, u*(∑ j, (D j).card) ≤ v*Fintype.card I*Fintype.card J ∧
      ∀ k, ∀ i ∉ D k, ∀ j ∉ D k, code k (X i) = code k (X j) → X i = X j := by
  choose D inj bound using (fun j => discard X (code j))
  refine ⟨D,?_,inj⟩
  apply le_trans (Nat.mul_le_mul_left u (sum_le_sum (fun j _ => bound j)))
  rw [sum_comm,mul_sum]
  have cap : ∀ k, (layer X (univ.image X) k).card ≤ Fintype.card I :=
    fun k => (card_filter_le _ _).trans (card_image_le.trans card_univ.le)
  have total := sum_le_sum (s := range (Fintype.card I)) (fun k _ => loss _ (cap k))
  rw [← sum_mul,← mul_sum _ _ v,full_count] at total
  exact total

def Matching (M : Finset (I × I)) : Prop :=
  ∀ z ∈ M, ∀ w ∈ M, (z.1 = w.1 ∨ z.1 = w.2 ∨ z.2 = w.1 ∨ z.2 = w.2) → z = w

def touched (M : Finset (I × I)) (D : Finset I) :=
  M.filter fun z => z.1 ∈ D ∨ z.2 ∈ D

omit [Fintype I] in
theorem disjoint_hits (M : Finset (I × I)) (D : Finset I) (ok : Matching M) :
    (touched M D).card ≤ D.card := by
  let pick := fun z : I × I => if z.1 ∈ D then z.1 else z.2
  apply card_le_card_of_injOn pick
  ·
    intro z hz
    have mem := (mem_filter.mp hz).2
    by_cases left : z.1 ∈ D
    · simp [pick,left]
    simpa only [pick,if_neg left] using mem.resolve_left left
  intro z hz w hw agree
  apply ok z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
  unfold pick at agree; split at agree <;> split at agree <;> tauto

omit [Fintype I] [DecidableEq B] in
theorem mismatch {f : A → B} {L : I → B} (M : Finset (I × I))
    (ok : Matching M) (eq : ∀ z ∈ M, L z.1 = L z.2)
    (D E : Finset I) (trust : ∀ i ∉ E, L i = f (X i))
    (unique : ∀ i ∉ D, ∀ j ∉ D, f (X i) = f (X j) → X i = X j) :
    (M.filter fun z => X z.1 ≠ X z.2).card ≤ D.card + E.card := by
  apply le_trans _ ((disjoint_hits M (D ∪ E) ok).trans (card_union_le _ _))
  apply card_le_card
  intro z hz
  obtain ⟨hz,ne⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,?_⟩
  by_contra! absent
  simp only [mem_union,not_or] at absent
  have same := (trust _ absent.1.2).symm.trans ((eq z hz).trans (trust _ absent.2.2))
  exact ne (unique _ absent.1.1 _ absent.2.1 same)

omit [Fintype I] in
/-- Match equal words greedily. Every duplicate except the first
can be charged to at most two records per pair. -/
theorem pair (S : Finset I) :
    ∃ M : Finset (I × I), Matching M ∧
      (∀ z ∈ M, z.1 ∈ S ∧ z.2 ∈ S ∧ z.1 ≠ z.2 ∧ X z.1 = X z.2) ∧
      S.card ≤ (S.image X).card + 2*M.card := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases distinct : Set.InjOn X S
  ·
    exact ⟨∅,by simp [Matching],by simp,by rw [card_image_of_injOn distinct]; omega⟩
  unfold Set.InjOn at distinct
  push_neg at distinct
  obtain ⟨i,hi,j,hj,same,diff⟩ := distinct
  let T := (S.erase i).erase j
  have mem : j ∈ S.erase i := mem_erase.mpr ⟨diff.symm,hj⟩
  have less : T ⊂ S := (erase_ssubset mem).trans (erase_ssubset hi)
  obtain ⟨M,disjoint,good,few⟩ := ih T less
  have out : ∀ z ∈ M, i ≠ z.1 ∧ i ≠ z.2 ∧ j ≠ z.1 ∧ j ≠ z.2 := by
    intro z hz
    obtain ⟨x,y,_⟩ := good z hz
    simp only [T,mem_erase] at x y
    exact ⟨x.2.1.symm,y.2.1.symm,x.1.symm,y.1.symm⟩
  have fresh : (i,j) ∉ M := fun h => (out _ h).1 rfl
  refine ⟨insert (i,j) M,?_,?_,?_⟩
  ·
    intro z hz w hw meet
    rcases mem_insert.mp hz with rfl|a
    ·
      rcases mem_insert.mp hw with rfl|b
      · rfl
      have t := out w b; simp only at meet; rcases t with ⟨t1,t2,t3,t4⟩; tauto
    rcases mem_insert.mp hw with rfl|b
    ·
      have t := out z a
      simp only at meet
      simp [t.1.symm, t.2.1.symm, t.2.2.1.symm, t.2.2.2.symm] at meet
    exact disjoint _ a _ b meet
  ·
    intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact ⟨hi,hj,diff,same⟩
    obtain ⟨x,y,l,e⟩ := good z a
    exact ⟨less.1 x,less.1 y,l,e⟩
  have size : T.card + 2 = S.card := by unfold T; have a := card_erase_add_one mem; have b := card_erase_add_one hi; omega
  have more := card_le_card (image_mono (f := X) less.1)
  rw [card_insert_of_not_mem fresh]
  omega

section Network
variable {V : Type} [Fintype V] [DecidableEq V]
    (port : J → V ≃ V) (blocks : V → I → A) (pairs : V → Finset (I × I))

/-- Count pairs of equal incoming words that came from distinct
left blocks, with one count per port. -/
def clashes :=
  ∑ x, ∑ j, ((pairs (port j x)).filter fun z => blocks x z.1 ≠ blocks x z.2).card

def Loss (code : J → A → B) (n u v : ℕ) :=
  ∀ S : Finset A, S.card ≤ n →
    u*(∑ j, (S.card - (S.image (code j)).card)) ≤ v*S.card*Fintype.card J

omit [DecidableEq V] in
theorem upper [Nonempty A] (code : J → A → B)
    (W : V → I → J → B) (E : V → Finset I)
    (ok : ∀ y, Matching (pairs y))
    (same : ∀ y, ∀ z ∈ pairs y, W y z.1 = W y z.2)
    (trust : ∀ x j, ∀ i ∉ E x, W (port j x) i j = code j (blocks x i))
    (corrupt : u*(∑ x, (E x).card) ≤ v*Fintype.card I*Fintype.card V)
    (small : Loss code (Fintype.card I) u v) :
    u*clashes port blocks pairs ≤
      2*v*Fintype.card I*Fintype.card J*Fintype.card V := by
  choose D budget clean using (fun x => weighted (blocks x) code (u := u) (v := v) small)
  have step : ∀ x j,
      ((pairs (port j x)).filter fun z => blocks x z.1 ≠ blocks x z.2).card ≤
        (D x j).card + (E x).card := by
    intro x j
    exact mismatch (blocks x) (L := fun i => W (port j x) i j) _ (ok _)
      (fun z hz => congrFun (same _ z hz) j) _ _ (trust x j) (clean x j)
  unfold clashes
  apply le_trans (Nat.mul_le_mul_left u (sum_le_sum (fun x _ => sum_le_sum (fun j _ => step x j))))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  have total := sum_le_sum (s := univ) (fun x _ => budget x)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at total
  have bad := Nat.mul_le_mul_left (Fintype.card J) corrupt
  linarith only [total,bad]

def opposed (z : I × I) : Finset V := univ.filter fun x => blocks x z.1 ≠ blocks x z.2

def ends (z : I × I) : Finset V := univ.filter fun y => z ∈ pairs y

def between (L R : Finset V) : ℕ :=
  ∑ j, (L.filter fun x => port j x ∈ R).card

/-- A one-sided consequence of mixing for a left set of density
at least 1/32. If the spectral error is at most σ√β for right
density β then β ≤ 40(edge density) + 1600σ². Here u,v encode
an upper bound v/u on 1600σ² times the number of records. -/
def Mixing (b u v : ℕ) :=
  ∀ L R : Finset V, Fintype.card V ≤ 32*L.card →
    u*b*Fintype.card J*R.card ≤ 40*u*b*between port L R +
      v*Fintype.card J*Fintype.card V

omit [DecidableEq V] in
theorem sum_pairs : (∑ z, (ends pairs z).card) = ∑ y, (pairs y).card := by
  simp only [ends,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_filter]
  simp

theorem double_count :
    (∑ z, between port (opposed blocks z) (ends pairs z)) = clashes port blocks pairs := by
  unfold clashes between
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro j _
  simp only [opposed,filter_filter,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter,← card_filter]
  congr 1
  ext z
  simp [ends,and_comm]

theorem lower
    (separate : ∀ z : I × I, z.1 ≠ z.2 → Fintype.card V ≤ 32*(opposed blocks z).card)
    (off : ∀ y, ∀ z ∈ pairs y, z.1 ≠ z.2)
    (mix : Mixing port (Fintype.card I) u v) :
    u*Fintype.card I*Fintype.card J*(∑ y, (pairs y).card) ≤
      40*u*Fintype.card I*clashes port blocks pairs +
        Fintype.card I*Fintype.card I*(v*Fintype.card J*Fintype.card V) := by
  rw [← sum_pairs,← double_count]
  have each : ∀ z : I × I, u*Fintype.card I*Fintype.card J*(ends pairs z).card ≤
      40*u*Fintype.card I*between port (opposed blocks z) (ends pairs z) +
        v*Fintype.card J*Fintype.card V := by
    intro z
    by_cases diff : z.1 ≠ z.2
    · exact mix _ _ (separate z diff)
    have none : ends pairs z = ∅ := by
      ext y
      simp only [Finset.not_mem_empty,iff_false]
      intro hy
      exact diff (off y z (mem_filter.mp hy).2)
    simp [none]
  have total := sum_le_sum (s := univ) (fun z _ => each z)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_id] at total
  exact total

theorem counted [Nonempty A] [Nonempty I] [Nonempty J] (code : J → A → B)
    (W : V → I → J → B) (E : V → Finset I)
    (ok : ∀ y, Matching (pairs y))
    (off : ∀ y, ∀ z ∈ pairs y, z.1 ≠ z.2)
    (same : ∀ y, ∀ z ∈ pairs y, W y z.1 = W y z.2)
    (trust : ∀ x j, ∀ i ∉ E x, W (port j x) i j = code j (blocks x i))
    (corrupt : u*(∑ x, (E x).card) ≤ v*Fintype.card I*Fintype.card V)
    (small : Loss code (Fintype.card I) u v)
    (separate : ∀ z : I × I, z.1 ≠ z.2 → Fintype.card V ≤ 32*(opposed blocks z).card)
    (mix : Mixing port (Fintype.card I) u v) :
    u*(∑ y, (pairs y).card) ≤ 81*v*Fintype.card I*Fintype.card V := by
  have low := lower port blocks pairs separate off mix
  have high := upper port blocks pairs code W E ok same trust corrupt small
  have both := Nat.mul_le_mul_left (40*Fintype.card I) high
  have pos : 0 < Fintype.card I*Fintype.card J := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [low,both]

theorem repeats {K Y : Type} [Fintype K] [DecidableEq Y] (W : I → J → B)
    (outer : K → (J → B) → Y) (p : ℕ)
    (packed : Fintype.card I ≤ (univ.image W).card + 2*p)
    (small : Loss outer (Fintype.card I) u v) :
    u*(∑ k, (Fintype.card I - (univ.image (outer k ∘ W)).card)) ≤
      v*Fintype.card I*Fintype.card K + 2*u*p*Fintype.card K := by
  let S := univ.image W
  have few : S.card ≤ Fintype.card I := card_image_le.trans card_univ.le
  have w := (small S few).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v few))
  have whole : ∀ k, Fintype.card I - (univ.image (outer k ∘ W)).card ≤
      S.card - (S.image (outer k)).card + 2*p := by
    intro k
    change Fintype.card I ≤ S.card + 2*p at packed
    have eq : S.image (outer k) = univ.image (outer k ∘ W) := image_image
    rw [eq]
    omega
  have total := Nat.mul_le_mul_left u (sum_le_sum (s := univ) (fun k _ => whole k))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_add] at total
  apply total.trans
  exact Nat.add_le_add w (le_of_eq (by ring))

/-- The two local-code inequalities and a one-sided mixing estimate
give a uniform bound on duplicate symbols. The intermediate records
W may be wrong on the declared exceptional indices E. -/
theorem robust [Nonempty A] [Nonempty I] [Nonempty J]
    {K Y : Type} [Fintype K] [DecidableEq Y] (code : J → A → B)
    (outer : K → (J → B) → Y) (W : V → I → J → B) (E : V → Finset I)
    (trust : ∀ x j, ∀ i ∉ E x, W (port j x) i j = code j (blocks x i))
    (corrupt : u*(∑ x, (E x).card) ≤ v*Fintype.card I*Fintype.card V)
    (first : Loss code (Fintype.card I) u v)
    (second : Loss outer (Fintype.card I) u v)
    (separate : ∀ z : I × I, z.1 ≠ z.2 → Fintype.card V ≤ 32*(opposed blocks z).card)
    (mix : Mixing port (Fintype.card I) u v) :
    u*(∑ y, ∑ k, (Fintype.card I - (univ.image (outer k ∘ W y)).card)) ≤
      163*v*Fintype.card I*Fintype.card K*Fintype.card V := by
  choose M ok prop many using (fun y => pair (W y) univ)
  have small := counted port blocks M code W E ok
    (fun y z hz => (prop y z hz).2.2.1) (fun y z hz => (prop y z hz).2.2.2)
    trust corrupt first separate mix
  have step := sum_le_sum (s := univ) (fun y _ => repeats (W y) outer (M y).card
    (by simpa only [card_univ] using many y) second)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← sum_mul,← mul_sum] at step
  have multiplied := Nat.mul_le_mul_right (Fintype.card K) small
  linarith only [step,multiplied]

end Network
end Direct.Mix
