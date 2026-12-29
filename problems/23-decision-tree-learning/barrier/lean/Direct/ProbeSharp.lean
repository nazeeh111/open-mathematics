import Direct.ProbeCap

/-! Removing the public sign from the trees on repaired graphs.
The two restricted trees share the original leaf budget. Every
reachable path fixes the sign, even if other tests are repeated. -/

open UniformBarrier Finset
open scoped Classical
noncomputable section

namespace Direct.Probe

variable {h q d s : ℕ} {I : Type} [DecidableEq I] (i : I)

def put (b : Bool) (x : Input I) : Input I :=
  fun j => if j = i then b else x j

def pin (b : Bool) : UniformBarrier.Tree I → UniformBarrier.Tree I
  | .leaf v => .leaf v
  | .ask j l r =>
    if j = i then (if b then pin b r else pin b l)
    else .ask j (pin b l) (pin b r)

def flipSign (f : Input I → Bool) :=
  ∀ x, f (put i false x) ≠ f (put i true x)

theorem pin_cost (b : Bool) (t : UniformBarrier.Tree I) :
    height (pin i b t) ≤ height t ∧ (pin i b t).leaves ≤ t.leaves ∧
    ∀ x, (pin i b t).run x = t.run (put i b x) := by
  induction t
  · simp [pin,UniformBarrier.Tree.leaves,height,UniformBarrier.Tree.run]
  rename_i j l r hl hr
  obtain ⟨a,b₁,c⟩ := hl
  obtain ⟨d,e,k⟩ := hr
  by_cases same : j = i
  · subst j; cases b <;> simp [pin,height,UniformBarrier.Tree.leaves,UniformBarrier.Tree.run,c,k,put] <;> omega
  simp only [pin,if_neg same,height,UniformBarrier.Tree.leaves]
  refine ⟨Nat.add_le_add_right (max_le_max a d) _,Nat.add_le_add b₁ e,?_⟩
  intro x
  simp [UniformBarrier.Tree.run,c,k,put,same]

theorem branch_agrees (j : I) (b : Bool) (S : Finset I) (free : j ∉ S)
    (x a : Input I) :
    Agrees (insert j S) x (put j b a) ↔ x j = b ∧ Agrees S x a := by
  constructor
  · intro eq; refine ⟨by simpa [put] using eq j (mem_insert_self _ _),?_⟩
    intro r hr
    have diff : r ≠ j := fun same => free (same ▸ hr)
    simpa [put,diff] using eq r (mem_insert_of_mem hr)
  rintro ⟨val,rest⟩ r hr
  by_cases same : r = j
  · simpa [same,put] using val
  simpa [put,same] using rest r ((mem_insert.mp hr).resolve_left same)

theorem split_sign (t : UniformBarrier.Tree I) (S : Finset I) (a : Input I)
    (openBit : i ∉ S)
    (opposite : ∀ x, Agrees S x a →
        t.run (put i false x) ≠ t.run (put i true x)) :
    ∃ l r : UniformBarrier.Tree I,
      height l + 1 ≤ height t ∧ height r + 1 ≤ height t ∧
      l.leaves + r.leaves ≤ t.leaves ∧
      ∀ x, Agrees S x a →
        l.run x = t.run (put i false x) ∧ r.run x = t.run (put i true x) := by
  induction t generalizing S a
  · exact (opposite a (fun _ _ => rfl) rfl).elim
  rename_i j L R ihl ihr
  simp only [height,UniformBarrier.Tree.leaves]
  by_cases same : j = i
  · subst j
    obtain ⟨hl,sl,el⟩ := pin_cost i false L
    obtain ⟨hr,sr,er⟩ := pin_cost i true R
    refine ⟨pin i false L,pin i true R,by omega,by omega,by omega,?_⟩
    intro x _
    simp [el,er,UniformBarrier.Tree.run,put]
  have lrun : ∀ x : Input I, x j = false → ∀ b,
      (UniformBarrier.Tree.ask j L R).run (put i b x) = L.run (put i b x) :=
    fun x hx b => by simp [UniformBarrier.Tree.run,put,same,hx]
  have rrun : ∀ x : Input I, x j = true → ∀ b,
      (UniformBarrier.Tree.ask j L R).run (put i b x) = R.run (put i b x) :=
    fun x hx b => by simp [UniformBarrier.Tree.run,put,same,hx]
  by_cases used : j ∈ S
  · cases bit : a j
    · have take := fun x (hx : Agrees S x a) => lrun x ((hx j used).trans bit)
      obtain ⟨l,r,d₁,d₂,size,eval⟩ := ihl S a openBit (fun x hx => by
        simpa only [take x hx] using opposite x hx)
      refine ⟨l,r,by omega,by omega,by omega,?_⟩
      intro x hx
      simpa only [take x hx] using eval x hx
    have take := fun x (hx : Agrees S x a) => rrun x ((hx j used).trans bit)
    obtain ⟨l,r,d₁,d₂,size,eval⟩ := ihr S a openBit (fun x hx => by
      simpa only [take x hx] using opposite x hx)
    refine ⟨l,r,by omega,by omega,by omega,?_⟩
    intro x hx
    simpa only [take x hx] using eval x hx
  have free : i ∉ insert j S := by simp [Ne.symm same,openBit]
  have lo : ∀ x, Agrees (insert j S) x (put j false a) →
      L.run (put i false x) ≠ L.run (put i true x) := by
    intro x hx
    obtain ⟨bit,ok⟩ := (branch_agrees j false S used x a).mp hx
    simpa only [lrun x bit] using opposite x ok
  have hi : ∀ x, Agrees (insert j S) x (put j true a) →
      R.run (put i false x) ≠ R.run (put i true x) := by
    intro x hx
    obtain ⟨bit,ok⟩ := (branch_agrees j true S used x a).mp hx
    simpa only [rrun x bit] using opposite x ok
  obtain ⟨l₀,l₁,d₀,d₁,s₁,e₁⟩ := ihl _ _ free lo
  obtain ⟨r₀,r₁,c₀,c₁,s₂,e₂⟩ := ihr _ _ free hi
  refine ⟨.ask j l₀ r₀,.ask j l₁ r₁,?_,?_,?_,?_⟩
  · simp only [height]; omega
  · simp only [height]; omega
  · simp only [UniformBarrier.Tree.leaves]; omega
  intro x hx
  cases b : x j
  · have here := e₁ x ((branch_agrees j false S used x a).mpr ⟨b,hx⟩)
    rw [lrun x b,lrun x b]; simpa [UniformBarrier.Tree.run,b] using here
  have here := e₂ x ((branch_agrees j true S used x a).mpr ⟨b,hx⟩)
  rw [rrun x b,rrun x b]; simpa [UniformBarrier.Tree.run,b] using here

omit [DecidableEq I] in
theorem post {f : Input I → Bool} (fn : Bool → Bool) (good : Bounded f d s) :
    Bounded (fun x => fn (f x)) d s := by
  obtain ⟨t,hd,hs,rfl⟩ := good
  let g := fun b => (UniformBarrier.Tree.leaf (fn b) : UniformBarrier.Tree I)
  have bounds : ∀ b, height (g b) ≤ 0 ∧ (g b).leaves ≤ 1 := by
    intro b; simp [g,height,UniformBarrier.Tree.leaves]
  obtain ⟨k,hk⟩ := chain_cost g bounds t
  refine ⟨chain g t,k.trans hd,?_,?_⟩
  · simpa using hk.trans (Nat.mul_le_mul_right _ hs)
  funext x; rw [chain_run]; rfl

theorem half_size {f : Input I → Bool} (opposite : flipSign i f) (good : Bounded f d s) :
    Bounded (fun x => f (put i false x)) (d-1) (s/2) := by
  obtain ⟨t,hd,hs,rfl⟩ := good
  obtain ⟨l,r,lh,rh,leaves,eval⟩ := split_sign i t ∅ (fun _ => false)
    (by simp) (fun x _ => opposite x)
  have pair := fun x => eval x (by simp [Agrees])
  by_cases useL : l.leaves ≤ s/2
  · exact ⟨l,by omega,useL,funext fun x => (pair x).1⟩
  have right : Bounded (fun x => t.run (put i true x)) (d-1) (s/2) :=
    ⟨r,by omega,by omega,funext fun x => (pair x).2⟩
  have swap : (fun x => !t.run (put i true x)) = (fun x => t.run (put i false x)) :=
    funext fun x => (show ∀ a b : Bool, a ≠ b → (!b) = a by decide) _ _ (opposite x)
  rw [← swap]; exact post Bool.not right

theorem restore {f : Input I → Bool} (opposite : flipSign i f)
    (tree : Bounded (fun x => f (put i false x)) d s) :
    Bounded f (1+d) (2*s) := by
  have one : Bounded (fun x : Input I => x i) 1 2 := by
    refine ⟨.ask i (.leaf false) (.leaf true),by simp [height],by simp [UniformBarrier.Tree.leaves],?_⟩
    funext x
    simp [UniformBarrier.Tree.run]
  let follow := fun z x => f (put i false x) != z
  have ok : ∀ b, Bounded (follow b) d s := fun b => post (fun w => w != b) tree
  have both := connect one ok
  have result : (fun x => follow (x i) x) = f := by
    funext x
    have keep : put i (x i) x = x := by funext j; by_cases e : j = i <;> simp [put,e]
    unfold follow
    cases hx : x i
    · rw [hx] at keep; simp [keep]
    rw [hx] at keep
    have opp := opposite x
    rw [keep] at opp
    exact (show ∀ a b : Bool, a ≠ b → (a != true) = b by decide) _ _ opp
  exact result ▸ both

/-- Sharp simultaneous depth and size bounds for the signed template.
The public bit really changes the answer at every input. -/
theorem sharp {f : Graph h → Input I → Bool} (locality : Local f q)
    (orient : Oriented f i) (flip : ∀ G, flipSign i (f G)) (good : YesCost f d s)
    (enough : q+1 ≤ h) (G : Graph h) :
    Bounded (f G) (1+(q+1)*(d-1)) (2*(s/2)^(q+1)) := by
  obtain ⟨J,_,size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin h))) (n := q+1)
    (by simpa using enough)
  apply restore i (flip G)
  let raw := fun c x => f (fill G c) (put i false x)
  have can : ∀ c ∈ J, Bounded (raw c) (d-1) (s/2) := fun c _ =>
    half_size i (flip _) (good _ ⟨_,filled G c⟩)
  have both := evaluate J raw can (vote J false)
  rw [size] at both
  have eq : (fun x => vote J false (J.filter (fun c => raw c x = true))) =
      (fun x => f G (put i false x)) := by
    funext x
    simpa [raw,put] using vote_correct locality orient G (put i false x) size
  rw [← eq]; exact both

theorem signed_target (a : Input I → Bool) (S : Input I → Finset (Edge h))
    (ind : ∀ x b, a (put i b x) = a x ∧ S (put i b x) = S x)
    (cost : ∀ x, (S x).card ≤ q)
    (good : YesCost (target i a S) d s) (enough : q+1 ≤ h) (G : Graph h) :
    Bounded (target i a S G) (1+(q+1)*(d-1)) (2*(s/2)^(q+1)) := by
  refine sharp i (target_local i a S cost) (target_oriented i a S) ?_ good enough G
  intro H x
  simp only [target,(ind x false).1,(ind x false).2,(ind x true).1,(ind x true).2]
  have lo : put i false x i = false := by simp [put]
  have hi : put i true x i = true := by simp [put]
  rw [lo,hi]
  exact (show ∀ y : Bool, (y != false) ≠ (y != true) by decide) _

end Direct.Probe
