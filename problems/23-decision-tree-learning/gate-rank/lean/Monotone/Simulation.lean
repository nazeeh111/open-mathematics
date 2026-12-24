import Monotone.Weighted

/-! A direct projection from interleaved raw probes to an outer tree.
The allowed sets in different blocks may be arbitrary and are kept separate. -/
namespace CubeTree.Product
open Tree
open scoped Classical
noncomputable section

variable {I J : Type}
abbrev Inputs (I J : Type) := I → Word J
abbrev Box (I J : Type) := I → Word J → Prop
abbrev Inner (I J : Type) := I → Word J → Bool

def join (x : Inputs I J) : Word (I × J) := fun p => x p.1 p.2

def Compatible (P : Box I J) (g : Inner I J) (y : Word I) :=
  ∀ i, ∃ z, P i z ∧ g i z = y i

def Safe (P : Box I J) (g : Inner I J) (w : I → ℕ) :=
  ∀ i, (∃ b, ∀ x, P i x → g i x = b) ∨ Hard (P i) (g i) (w i + 1)

def Reads (T : Tree (I × J)) (P : Box I J) (g : Inner I J) (f : Word I → Bool) :=
  ∀ x : Inputs I J, (∀ i, P i (x i)) → T.eval (join x) = f (fun i => g i (x i))

def Project (P : Box I J) (g : Inner I J) (f : Word I → Bool) (w : I → ℕ)
    (r : ℕ) :=
  ∃ A : Tree I, A.weighted w ≤ r ∧ ∀ y, Compatible P g y → A.eval y = f y

variable {P : Box I J} {g : Inner I J} {f : Word I → Bool} {w : I → ℕ}
  {i : I} {j : J} {a b : Tree (I × J)}

def narrow (P : Box I J) (i : I) (j : J) (v : Bool) : Box I J :=
  fun k x => P k x ∧ (k = i → x j = v)

lemma self_narrow (P : Box I J) (i : I) (j : J) (v : Bool) :
    narrow P i j v i = slice (P i) j v := by
  funext x
  simp [narrow,slice]

lemma narrow_safe {z : I → ℕ} {v : Bool} (ok : Safe P g w)
    (same : ∀ k, i ≠ k → z k = w k)
    (at_i : (∃ y, ∀ x, slice (P i) j v x → g i x = y) ∨
      Hard (slice (P i) j v) (g i) (z i + 1)) :
    Safe (narrow P i j v) g z := by
  intro k
  by_cases h : k = i
  · subst k; rw [self_narrow]; exact at_i
  · have eq : narrow P i j v k = P k := by funext x; simp [narrow,h]
    rw [eq, same k (Ne.symm h)]
    exact ok k

lemma narrow_compat {y : Word I} {v : Bool} (h : Compatible P g y)
    (at_i : ∃ x, slice (P i) j v x ∧ g i x = y i) :
    Compatible (narrow P i j v) g y := by
  intro k
  by_cases e : k = i
  · subst k; rw [self_narrow]; exact at_i
  · obtain ⟨x,hx,eq⟩ := h k
    exact ⟨x, ⟨hx,fun he => (e he).elim⟩,eq⟩

lemma narrow_reads (hh : Reads (.ask (i,j) a b) P g f) (v : Bool) :
    Reads (if v then b else a) (narrow P i j v) g f := by
  intro x hx
  have t := hh x (fun k => (hx k).1)
  have e : join x (i,j) = v := (hx i).2 rfl
  cases v <;> simpa [eval,e] using t

lemma pull {v : Bool} {z : I → ℕ} {r m : ℕ}
    (lift : ∀ y, Compatible P g y → Compatible (narrow P i j v) g y)
    (p : Project (narrow P i j v) g f z r) (le : r ≤ m) :
    Project P g f z m := by
  obtain ⟨A,wA,hA⟩ := p
  exact ⟨A,wA.trans le,fun y hy => hA y (lift y hy)⟩

lemma promote {z : I → ℕ} {r m : ℕ}
    (p : Project P g f z r) (inc : w i ≤ z i + 1)
    (eq : ∀ k, i ≠ k → w k = z k) (le : r < m) :
    Project P g f w m := by
  obtain ⟨A,wA,hA⟩ := p
  refine ⟨A.prune i, (weight_prune i A inc eq).trans (by omega), ?_⟩
  intro y hy
  rw [eval_prune, hA y hy]

lemma request {v₀ v₁ : Bool} {r m : ℕ} (cost : w i = 0)
    (p : Project (narrow P i j false) g f w r)
    (q : Project (narrow P i j true) g f w m)
    (low : ∀ x, slice (P i) j false x → g i x = v₀)
    (high : ∀ x, slice (P i) j true x → g i x = v₁)
    (ne : v₀ ≠ v₁) : Project P g f w (fork r m) := by
  obtain ⟨A,wA,hA⟩ := p
  obtain ⟨B,wB,hB⟩ := q
  have av (y) (hy : Compatible P g y) (e : y i = v₀) : A.eval y = f y := by
    apply hA y
    apply narrow_compat hy
    obtain ⟨x,hx,he⟩ := hy i
    have b0 : x j = false := by
      cases k : x j
      · rfl
      · exact (ne (by rw [← e, ← he, high x ⟨hx,k⟩])).elim
    exact ⟨x,⟨hx,b0⟩,he⟩
  have bv (y) (hy : Compatible P g y) (e : y i = v₁) : B.eval y = f y := by
    apply hB y
    apply narrow_compat hy
    obtain ⟨x,hx,he⟩ := hy i
    have b1 : x j = true := by
      cases k : x j
      · exact (ne (by rw [← e, ← he, low x ⟨hx,k⟩])).elim
      · rfl
    exact ⟨x,⟨hx,b1⟩,he⟩
  cases v₀ <;> cases v₁
  · exact (ne rfl).elim
  · refine ⟨.ask i A B, by simpa [weighted,cost] using fork_mono wA wB, ?_⟩
    intro y hy
    cases e : y i
    · simpa [eval,e] using av y hy e
    · simpa [eval,e] using bv y hy e
  · refine ⟨.ask i B A, ?_, ?_⟩
    · have h := fork_mono wB wA
      have h' : fork m r = fork r m := by unfold fork; split <;> split <;> omega
      simpa [weighted,cost,h'] using h
    intro y hy
    cases e : y i
    · simpa [eval,e] using bv y hy e
    · simpa [eval,e] using av y hy e
  · exact (ne rfl).elim

lemma split_const {Q : Word J → Prop} {u : Word J → Bool}
    (h : ¬Hard Q u 1) : ∃ b, ∀ x, Q x → u x = b := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply live_hard
  intro y
  apply Classical.byContradiction
  intro no
  apply hn
  refine ⟨!y,fun x hx => ?_⟩
  have ne : u x ≠ y := fun e => no ⟨x,hx,e⟩
  cases y <;> cases v : u x <;> simp_all

theorem simulate (T : Tree (I × J)) (ok : Safe P g w)
    (reads : Reads T P g f) : Project P g f w T.rank := by
  induction T generalizing P w with
  | leaf b =>
    refine ⟨.leaf b, le_rfl, ?_⟩
    intro y hy
    choose x hx he using hy
    have eq : (fun i => g i (x i)) = y := funext he
    simpa only [eq,eval] using reads x hx
  | ask p a b ha hb =>
    obtain ⟨i,j⟩ := p
    rw [rank]
    have descend (v : Bool) (z : I → ℕ) (same : ∀ k, i ≠ k → z k = w k)
        (at_i : (∃ y, ∀ x, slice (P i) j v x → g i x = y) ∨
          Hard (slice (P i) j v) (g i) (z i + 1)) :
        Project (narrow P i j v) g f z (if v then b.rank else a.rank) := by
      have safe := narrow_safe ok same at_i
      have step := narrow_reads reads v
      cases v
      · exact ha safe step
      · exact hb safe step
    have wait (v : Bool) (z : I → ℕ) (same : ∀ k, i ≠ k → z k = w k)
        (keep : Hard (slice (P i) j v) (g i) (z i + 1)) :
        Project P g f z (if v then b.rank else a.rank) :=
      pull (fun _ h => narrow_compat h (hard_live keep _)) (descend v z same (.inr keep)) le_rfl
    obtain ⟨la,lb,strict⟩ := fork_bounds a.rank b.rank
    have bound (v : Bool) : (if v then b.rank else a.rank) ≤ fork a.rank b.rank :=
      by cases v; exact la; exact lb
    by_cases fixed : ∃ y, ∀ x, P i x → g i x = y
    · obtain ⟨y,hy⟩ := fixed
      by_cases present : ∃ x, P i x
      · obtain ⟨z,hz⟩ := present
        have h := descend (z j) w (fun _ _ => rfl) (.inl ⟨y,fun x hx => hy x hx.1⟩)
        refine pull ?_ h (bound _)
        intro x hx
        apply narrow_compat hx
        obtain ⟨u,hu,eq⟩ := hx i
        exact ⟨z,⟨hz,rfl⟩,by rw [hy z hz,←eq,hy u hu]⟩
      · refine ⟨.leaf false,Nat.zero_le _,fun _ h => ?_⟩
        obtain ⟨x,hx,_⟩ := h i
        exact (present ⟨x,hx⟩).elim
    have hard := (ok i).resolve_left fixed
    by_cases stays : ∃ v, Hard (slice (P i) j v) (g i) (w i + 1)
    · obtain ⟨v,hv⟩ := stays
      obtain ⟨A,c,e⟩ := wait v w (fun _ _ => rfl) hv
      exact ⟨A,c.trans (bound v),e⟩
    have lost : ∀ v, ¬Hard (slice (P i) j v) (g i) (w i+1) :=
      fun v h => stays ⟨v,h⟩
    by_cases free : w i = 0
    · rw [free] at lost
      obtain ⟨lo,hlo⟩ := split_const (lost false)
      obtain ⟨hi,hhi⟩ := split_const (lost true)
      have diff : lo ≠ hi := by
        intro e
        apply fixed
        refine ⟨hi,fun z hz => ?_⟩
        cases q : z j
        · exact (hlo z ⟨hz,q⟩).trans e
        · exact hhi z ⟨hz,q⟩
      exact request free (descend false w (fun _ _ => rfl) (.inl ⟨lo,hlo⟩))
         (descend true w (fun _ _ => rfl) (.inl ⟨hi,hhi⟩)) hlo hhi diff
    · let z := Function.update w i (w i - 1)
      have eq : ∀ k, i ≠ k → z k = w k :=
        fun k h => Function.update_of_ne (Ne.symm h) _ _
      have inc : z i + 1 = w i := by simp only [z,Function.update_self]; omega
      have dropped (v) : Hard (slice (P i) j v) (g i) (z i + 1) := by
        rw [inc]; exact loss hard lost v
      obtain ⟨v,hv⟩ : ∃ v : Bool, (if v then b.rank else a.rank) < fork a.rank b.rank :=
        strict.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      exact promote (wait v z eq (dropped v)) inc.ge (fun k h => (eq k h).symm) hv

theorem composition (T : Tree (I × J)) (hard : ∀ i, Hard (fun _ => True) (g i) (w i+1))
    (computes : ∀ x : Inputs I J, T.eval (join x) = f (fun i => g i (x i))) :
    ∃ A : Tree I, A.weighted w ≤ T.rank ∧ ∀ y, A.eval y = f y := by
  obtain ⟨A,c,h⟩ := simulate (P:=fun _ _ => True) (g:=g) (w:=w) (f:=f)
    T (fun i => Or.inr (hard i)) (fun x _ => computes x)
  exact ⟨A,c,fun y => h y (fun i => hard_live (hard i) (y i))⟩
end
end CubeTree.Product
