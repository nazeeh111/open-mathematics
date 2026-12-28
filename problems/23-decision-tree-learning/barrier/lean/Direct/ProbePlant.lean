import Direct.ProbeCap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Direct.ProbeSharp

/-! Accuracy limits under planting. A finite sample space Z
can give uniform inputs or repeat different inputs with different
multiplicities. A repair adds the clique selected by one assignment. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Probe.Plant

variable {h q d s r : ℕ} {I Z : Type} [Fintype Z]

def add (G : Graph h) (w : Assignment h) (e : Edge h) :=
  if e.1.1 < e.2.1 ∧ w e.1.1 = e.1.2 ∧ w e.2.1 = e.2.2 then true else G e

def meet (e : Edge h) : Finset (Assignment h) :=
  univ.filter fun w => e.1.1 < e.2.1 ∧ w e.1.1 = e.1.2 ∧ w e.2.1 = e.2.2

theorem clique (G : Graph h) (w : Assignment h) : Clique (add G w) w := by
  intro i j lt
  simp [add,lt]

theorem fraction (e : Edge h) :
    h*h*(meet e).card ≤ Fintype.card (Assignment h) := by
  let i := e.1.1
  let j := e.2.1
  let write := fun p : (Fin h × Fin h) × ↥(meet e) => fun k : Fin h =>
    if k = i then p.1.1 else if k = j then p.1.2 else p.2.val k
  have inj : Function.Injective write := by
    rintro ⟨⟨a,b⟩,x⟩ ⟨⟨c,t⟩,y⟩ same
    obtain ⟨lt,hx,kx⟩ := (mem_filter.mp x.property).2
    obtain ⟨_,hy,ky⟩ := (mem_filter.mp y.property).2
    have neq : j ≠ i := ne_of_gt lt
    have ac : a = c := by simpa only [write,if_true] using congrFun same i
    have bt : b = t := by simpa [write,neq] using congrFun same j
    have xy : x = y := by
      apply Subtype.ext
      funext k
      by_cases u : k = i
      · subst k; exact hx.trans hy.symm
      by_cases v : k = j
      · subst k; exact kx.trans ky.symm
      simpa [write,u,v] using congrFun same k
    rw [ac,bt,xy]
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective write inj

theorem changed {f : Graph h → Input I → Bool} (cost : Local f q)
    (G : Graph h) (x : Input I) :
    h*h*(univ.filter fun w => f (add G w) x ≠ f G x).card ≤
      q*Fintype.card (Assignment h) := by
  obtain ⟨S,limit,valid⟩ := cost G x
  have sub : (univ.filter fun w => f (add G w) x ≠ f G x) ⊆ S.biUnion meet := by
    intro w hw
    by_contra miss
    apply (mem_filter.mp hw).2
    apply valid
    intro e he
    have outside : ¬(e.1.1 < e.2.1 ∧ w e.1.1 = e.1.2 ∧ w e.2.1 = e.2.2) :=
      fun ev => miss (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,ev⟩⟩)
    exact if_neg outside
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  have le := sum_le_sum (s := S) (fun e _ => fraction e)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at le
  exact le.trans (Nat.mul_le_mul_right _ limit)

section Sampling

variable {W : Type} [Fintype W] {H k : ℕ}

def allBad (S : Finset W) (T : Finset (Fin r)) :=
  univ.filter fun v : Fin r → W => ∀ i ∈ T, v i ∈ S

def many (S : Finset W) (v : Fin r → W) (k : ℕ) :=
  k ≤ (univ.filter fun i => v i ∈ S).card

theorem at_positions (S : Finset W) (T : Finset (Fin r)) (num : T.card = k)
    (prob : H*S.card ≤ q*Fintype.card W) :
    H^k*(allBad S T).card ≤ q^k*Fintype.card (Fin r → W) := by
  let split : ↥(allBad S T) → (↥T → ↥S) × (↥(Tᶜ) → W) :=
    fun v => (fun i => ⟨v.val i.val,(mem_filter.mp v.property).2 i.val i.property⟩,
      fun i => v.val i.val)
  have inj : Function.Injective split := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst he) ⟨i,hi⟩)
    exact congrFun (congrArg Prod.snd he) ⟨i,mem_compl.mpr hi⟩
  have bound := Fintype.card_le_of_injective split inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun] at bound
  simp only [Fintype.card_coe,card_compl,Fintype.card_fin,num] at bound
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [← mul_assoc,← mul_pow,Fintype.card_fun,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left prob k)).trans
  have le : k ≤ r := by simpa only [num,Fintype.card_fin] using card_le_univ T
  rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le le]

theorem tail_bound (S : Finset W) (prob : H*S.card ≤ q*Fintype.card W) :
    H^k*(univ.filter fun v : Fin r → W => many S v k).card ≤
      (r.choose k*q^k)*Fintype.card (Fin r → W) := by
  let U := (univ : Finset (Fin r)).powersetCard k
  have sub : (univ.filter fun v : Fin r → W => many S v k) ⊆ U.biUnion (allBad S) := by
    intro v hv
    obtain ⟨T,le,size⟩ := exists_subset_card_eq (mem_filter.mp hv).2
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp (le hi)).2⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  have count := sum_le_sum (s := U) (fun T hT => at_positions S T (mem_powersetCard.mp hT).2 prob)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_assoc] at count
  simpa only [U,card_powersetCard,card_univ,Fintype.card_fin] using count

theorem choose_draw [Nonempty W] (S : Z → Finset W)
    (prob : ∀ z, H*(S z).card ≤ q*Fintype.card W) :
    ∃ v : Fin r → W, H^k*(univ.filter fun z => many (S z) v k).card ≤
      (r.choose k*q^k)*Fintype.card Z := by
  by_contra! larger
  have low := sum_lt_sum_of_nonempty univ_nonempty (fun v _ => larger v)
  have high := sum_le_sum (s := univ) (fun z _ => tail_bound (r := r) (k := k) (S z) (prob z))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum] at low high
  simp only [card_filter] at low high
  rw [sum_comm] at low
  have clash := low.trans_le high
  exact lt_irrefl _ (show Fintype.card (Fin r → W)*(r.choose k*q^k*Fintype.card Z) <
      Fintype.card (Fin r → W)*(r.choose k*q^k*Fintype.card Z) by convert clash using 1; ring)

end Sampling

def missed (f : Graph h → Input I → Bool) (G : Graph h) (x : Input I) :=
  univ.filter fun w => f (add G w) x ≠ f G x

def wrong (read : Fin r → Bool) (b : Bool) :=
  (univ.filter fun j => read j ≠ b).card

def elect (T : Finset (Fin r)) := decide (r < 2*T.card)

theorem vote_loss (read : Fin r → Bool) (b : Bool)
    (err : elect (univ.filter fun i => read i = true) ≠ b) :
    (r+1)/2 ≤ wrong read b := by
  have part := filter_card_add_filter_neg_card_eq_card (s := univ) (fun j => read j = true)
  rw [card_univ,Fintype.card_fin] at part
  unfold elect at err
  cases b
  ·
    rw [wrong]
    simp only [Bool.not_eq_false]
    have lo := of_decide_eq_true (Bool.eq_true_of_not_eq_false err)
    omega
  have hi := of_decide_eq_false (Bool.eq_false_of_not_eq_true err)
  simp only [wrong,ne_eq]
  omega

/-- With arbitrary adaptive edge probes, use majority on r planted
cliques. The coefficient counts subsets of the threshold size.
If r is one, the bound is q/h² with no extra factor. -/
theorem adaptive {f : Graph h → Input I → Bool}
    (cost : Local f q) (good : YesCost f d s) (G : Graph h) (draw : Z → Input I) (r : ℕ) :
    let k := (r+1)/2
    ∃ t : UniformBarrier.Tree I, height t ≤ r*d ∧ t.leaves ≤ s^r ∧
      (h*h)^k*(univ.filter fun z => t.run (draw z) ≠ f G (draw z)).card ≤
        r.choose k*q^k*Fintype.card Z := by
  let k := (r+1)/2
  letI : Nonempty (Assignment h) := ⟨id⟩
  obtain ⟨v,bound⟩ := choose_draw (r := r) (k := k)
    (fun z => missed f G (draw z)) (fun z => changed cost G (draw z))
  let F := fun i => f (add G (v i))
  have yes : ∀ i ∈ univ, Bounded (F i) d s := fun i _ => good _ ⟨_,clique G (v i)⟩
  obtain ⟨t,height,size,run⟩ := evaluate univ F yes elect
  rw [card_univ,Fintype.card_fin] at height size
  refine ⟨t,height,size,?_⟩
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  have err := (mem_filter.mp hz).2
  rw [run] at err
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have manyWrong := vote_loss (fun i => F i (draw z)) _ err
  simpa only [many,missed,mem_filter,mem_univ,true_and,wrong,F] using manyWrong

variable [DecidableEq I] (i : I)

def disj (F : Fin r → Input I → Bool) (x : Input I) :=
  decide (univ.filter fun j => F j x = true).Nonempty

def signed (F : Fin r → Input I → Bool) (x : Input I) :=
  disj F x != x i

omit [DecidableEq I] in
theorem chain_or (F : Fin r → Input I → Bool) (trees : ∀ j, Bounded (F j) d s) :
    Bounded (signed i F) (1+r*d) (2*s^r) := by
  have sign : Bounded (fun x : Input I => x i) 1 2 := by
    refine ⟨.ask i (.leaf false) (.leaf true),by simp [height],by simp [UniformBarrier.Tree.leaves],?_⟩
    funext x
    simp [UniformBarrier.Tree.run]
  have all := evaluate univ F (fun j _ => trees j) (fun T => decide T.Nonempty)
  rw [card_univ,Fintype.card_fin] at all
  exact connect (g := fun b x => disj F x != b) sign (fun b => post (fun w => w != b) all)

theorem full (S : Finset (Assignment h)) (v : Fin r → Assignment h)
    (ev : ∀ j, v j ∈ S) : many S v r := by
  simp [many,ev]

/-- With a public sign there is no binomial factor. -/
theorem oriented {f : Graph h → Input I → Bool} (cost : Local f q)
    (orient : Oriented f i) (flip : ∀ H, flipSign i (f H))
    (good : YesCost f d s) (G : Graph h) (draw : Z → Input I) (r : ℕ) :
    ∃ t : UniformBarrier.Tree I, height t ≤ 1+r*(d-1) ∧ t.leaves ≤ 2*(s/2)^r ∧
      (h*h)^r*(univ.filter fun z => t.run (draw z) ≠ f G (draw z)).card ≤
        q^r*Fintype.card Z := by
  letI : Nonempty (Assignment h) := ⟨id⟩
  let x := fun z => put i false (draw z)
  obtain ⟨v,bound⟩ := choose_draw (r := r) (k := r)
    (fun z => missed f G (x z)) (fun z => changed cost G (x z))
  rw [Nat.choose_self,one_mul] at bound
  let F := fun j y => f (add G (v j)) (put i false y)
  have trees : ∀ j, Bounded (F j) (d-1) (s/2) :=
    fun j => half_size i (flip _) (good _ ⟨_,clique G (v j)⟩)
  obtain ⟨t,height,size,run⟩ := chain_or i F trees
  refine ⟨t,height,size,?_⟩
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,full _ _ ?_⟩
  intro j
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro same
  apply (mem_filter.mp hz).2
  rw [run]
  have eq : disj F (draw z) = f G (x z) := by
    cases original : f G (x z)
    ·
      have zero : ∀ k, F k (draw z) = false := by
        intro k
        have rule := orient G (add G (v k)) (fun e he => by simp [add,he]) (x z)
            (by simpa [x,put] using original)
        simpa [x,F,put] using rule
      simp [disj,zero]
    exact decide_eq_true ⟨j,mem_filter.mpr ⟨mem_univ _,same.trans original⟩⟩
  rw [signed,eq]
  have keep : put i (draw z i) (draw z) = draw z := by
    funext k
    by_cases hki : k = i <;> simp [put,hki]
  cases side : draw z i
  ·
    rw [side] at keep
    simp [x,keep]
  rw [side] at keep
  have opposite := flip G (draw z)
  rw [keep] at opposite
  exact (show ∀ a b : Bool, a ≠ b → (a != true) = b by decide) _ _ opposite


/-- One repair with uniform error. Both the depth and the number
of leaves stay within the original promise. -/
theorem uniform [Fintype I] (p : Input I → Reader h) (cost : ∀ x, (p x).cost ≤ q)
    (good : YesCost (fun G x => (p x).run G) d s) (G : Graph h) :
    ∃ t : UniformBarrier.Tree I, height t ≤ d ∧ t.leaves ≤ s ∧
      h*h*(univ.filter fun x => t.run x ≠ (p x).run G).card ≤ q*2^Fintype.card I := by
  have can := adaptive (adaptive_local p cost) good G id 1
  simpa only [show (1+1)/2 = (1:ℕ) by decide,one_mul,pow_one,Nat.choose_self,
    id_eq,Input,Fintype.card_fun,Fintype.card_bool] using can

theorem formula (a : Input I → Bool) (S : Input I → Finset (Edge h))
    (ind : ∀ x b, a (put i b x) = a x ∧ S (put i b x) = S x)
    (cost : ∀ x, (S x).card ≤ q)
    (good : YesCost (target i a S) d s) (G : Graph h) (draw : Z → Input I) (r : ℕ) :
    ∃ t : UniformBarrier.Tree I, height t ≤ 1+r*(d-1) ∧ t.leaves ≤ 2*(s/2)^r ∧
      (h*h)^r*(univ.filter fun z => t.run (draw z) ≠ target i a S G (draw z)).card ≤
        q^r*Fintype.card Z := by
  refine oriented i (target_local i a S cost) (target_oriented i a S) ?_ good G draw r
  intro H x
  simp only [target,(ind x false).1,(ind x false).2,(ind x true).1,(ind x true).2]
  rw [show put i false x i = false by simp [put],show put i true x i = true by simp [put]]
  exact (show ∀ y : Bool, (y != false) ≠ (y != true) by decide) _

end Direct.Probe.Plant
